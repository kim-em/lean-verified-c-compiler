/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VerifiedCC.C.SemTestsRetMem
import VerifiedCC.C.SemTestsStructAbi
import VerifiedCC.C.RevealSharedFacts
import VerifiedCC.C.WritableFacts
import VerifiedCCSpec.C.MInv

/-!
# Regression tests of the C semantics: the shared bytes' resolution at a return with a result object

Definitions-only tests of `Step.retOutMem` and `Step.retOutMemMissing`
(Quake Q5 PR C1a-i) at the handover's resolution of the shared bytes'
dead fragments (`Mem.RevealShared`; C2b of #267's indeterminate-read
fix, docs/design/CHOICE-ORACLE.md, section 10; docs/C-SEMANTICS.md,
*Restrictions*, 1), and of their placement refusals.

The fixture is `SemTestsRetMem`'s function `s`, which returns a
`struct t` of 24 bytes in memory, with its result object
(`SemTestsRetMem.bufBlk`, block 1, at 4096). Two blocks are added:
- `saved` (block 2) is shared, at `0x2000`, and holds fragment 0 of a
  pointer to block 3;
- block 3 is dead and has no address. In `mH` it is `huge`, which fits
  the address space (`Block.Fits`), but whose one bounded address its
  alignment allows, 64, is `s`'s, a block alive throughout `huge`'s
  lifetime. In `mB` it is `small`, 4 bytes, which can be placed.

`mH` is well formed (`mH_minv`, with a placement past the bound). No
`Mem.DeadAddr` exists for `huge`, because the one bounded address its
alignment and size allow, 64, collides with `s`, which is alive
throughout `huge`'s lifetime (`huge_no_reveal`; so `mH` has no bounded
placement either, `mH_no_bounded`). So the shared bytes cannot be
resolved:
* `retMem_refused`: a return of 24 zero bytes stores them and converts
  the result object's address, and then the return is refused
  (`Step.retOutMemRefused`), with no return event and no result given
  back; `retMem_only_refused`: that is its only step;
* `retMemMissing_refused`, `retMemMissing_only_refused`: the
  missing-result return state that falling through to the closing `}`
  gives (`Step.nullStop`) is refused too, and only refused
  (`Step.retOutMemMissingRefused`);
* `retMem_refused_fault`: in the open semantics that state is a fault,
  not undefined behaviour.

From `mB` the two returns resolve the byte (`retMem_resolved_step`,
`retMemMissing_resolved_step`), and every such return gives back the
result object's address (with a value) or keeps the result object's
bytes (without one), and gives `saved` in the event the low byte of the
address the waiting memory records for `small`
(`retMem_resolved_every`, `retMemMissing_resolved_every`).

The valued return from either memory is not undefined, with any label
(`retMem_never_wrong`): the empty choice of addresses gives the shape
`Step.retOutMemShareUB` asks to have no choice for. (The missing-value
return from `mH` is only refused, `retMemMissing_only_refused`.)

`Step.retOutMemShareUB` does apply to a return from `mB` whose bytes
hold a fragment of a pointer past the end of the live `saved`
(`bsPast`): no choice of addresses exposes it, since recording
addresses cannot repair `PtrToInt`'s offset check (`bsPast_no_expose`).
That return goes wrong silently (`retPast_wrong`) and is not refused
(`retPast_not_refused`); every step it has, with any label, is that
silent `.wrong` (`retPast_only_wrong`).

`mG` is `mH` without the result object: a return with a value can only
be the environment's violation (`gone_only_envWrong`, by
`Step.retOutMemGone`, whatever the placement), while one without a
value, which skips the store, is still refused (`gone_missing_refused`).
-/

namespace VerifiedCC.C.SemTestsRetMemRefused

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests (T)
open VerifiedCC.C.SemTestsRetMem

/-! ### The fixture -/

/-- `saved`: one byte, shared at `0x2000`, holding fragment 0 of a
pointer to block 3. -/
def savedH : Block :=
  { size := 1, align := 1, contents := fun _ => .frag (.blk 3 0 .whole) 0, alive := true, addr := some 0x2000,
    exposed := true, born := 0, died := none, shared := true, kind := .object true, owner := .unit,
    ty := .unknown }

/-- `huge`: dead, with no address. It fits (`Block.Fits`), but with
its alignment and size the one bounded address is 64, `s`'s. -/
def hugeH : Block :=
  { size := Mem.addrBound - 64, align := 64, contents := fun _ => .int 0, alive := false, addr := none,
    exposed := false, born := 0, died := some 1, kind := .object true, owner := .unit,
    ty := .unknown }

/-- `small`: dead, 4 bytes, with no address. -/
def smallH : Block := { hugeH with size := 4, align := 4 }

/-- The fixture's memory, given block 1 (`r`) and the dead block 3
(`d`). -/
def memD (r : Option Block) (d : Block) : Mem :=
  { blocks := fun b => if b = 0 then some sBlk else if b = 1 then r else if b = 2 then some savedH
      else if b = 3 then some d else none,
    next := 4, clock := 1, retMasks := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false, handoffViews := [] }

/-- The memory of the refused return, before the store. -/
def mH : Mem := memD (some bufBlk) hugeH
/-- The memory of the resolved return, before the store. -/
def mB : Mem := memD (some bufBlk) smallH
/-- `mH` without the result object. -/
def mG : Mem := memD none hugeH

/-- The 24 zero bytes of the returned `struct t`. -/
def bs24 : List AByte := List.replicate 24 (.int 0)

/-- The result object after the store. -/
def bufStored : Block := Mem.setBytes bufBlk 0 bs24

/-! ### Well-formedness -/

/-- A placement of the fixture: block 3 at `pl3`. -/
def plD (pl3 : Nat) (b : BlockId) : Nat :=
  if b = 0 then 64 else if b = 1 then 4096 else if b = 2 then 0x2000 else pl3

theorem memD_consistent {r d : Block} {pl3 : Nat} (ha : r.addr = some 4096) (hs : r.size = 24) (hal : r.align = 8)
    (hd : d.addr = none) (hf : d.Fits) (h0 : pl3 % d.align = 0) (h1 : 0x2001 ≤ pl3) :
    Mem.Consistent (memD (some r) d) (plD pl3) := by
  refine ⟨?_, ?_, by simp [memD]⟩
  · intro b blk h
    rcases b with _ | _ | _ | _ | b <;> simp [memD] at h <;> subst h
    · simp [plD, sBlk, Block.Fits, Mem.addrBound]
    · simp [plD, Block.Fits, Mem.addrBound, ha, hs, hal]
    · simp [plD, savedH, Block.Fits, Mem.addrBound]
    · simp [plD, hd, hf, h0]; omega
  · intro b b' blk blk' hne h h' _ _
    rcases b with _ | _ | _ | _ | b <;> rcases b' with _ | _ | _ | _ | b' <;>
      simp [memD] at h h' hne <;> subst h <;> subst h' <;> simp [plD, sBlk, savedH, hs] <;> omega

theorem hugeH_fits : hugeH.Fits := by simp [Block.Fits, hugeH, Mem.addrBound]
theorem smallH_fits : smallH.Fits := by simp [Block.Fits, smallH, hugeH, Mem.addrBound]

/-! ### Memories like the fixture -/

/-- A memory that is the fixture's at blocks 0, 2 and 3 (`d`) and
beyond, and whose block 1, if any, is shared and holds no fragment. -/
structure LikeR (m : Mem) (d : Block) : Prop where
  b0 : m.blocks 0 = some sBlk
  b2 : m.blocks 2 = some savedH
  b3 : m.blocks 3 = some d
  big : ∀ b : Nat, 4 ≤ b → m.blocks b = none
  b1 : ∀ r, m.blocks 1 = some r → r.shared = true ∧ ∀ i p j, r.contents i ≠ .frag p j

theorem memD_likeR {r : Option Block} {d : Block}
    (hr : ∀ r', r = some r' → r'.shared = true ∧ ∀ i p j, r'.contents i ≠ .frag p j) : LikeR (memD r d) d :=
  ⟨rfl, rfl, rfl, fun b hb => by
    have h4 : ∀ k : Nat, k < 4 → b ≠ k := fun k hk h => by subst h; exact absurd hb (by omega)
    simp only [memD, h4 0 (by decide), h4 1 (by decide), h4 2 (by decide), h4 3 (by decide), ite_false],
    fun r' h => hr r' h⟩

theorem bufBlk_ok : ∀ r', some bufBlk = some r' → r'.shared = true ∧ ∀ i p j, r'.contents i ≠ .frag p j := by
  rintro r' ⟨⟩; exact ⟨rfl, fun _ _ _ h => by cases h⟩

theorem bufStored_noFrag : ∀ i p j, bufStored.contents i ≠ .frag p j := by
  intro i p j
  by_cases hi : i < 24
  · simp only [bufStored, bs24, Mem.setBytes, Nat.zero_le, true_and, List.length_replicate, Nat.zero_add, hi,
      ↓reduceIte, Nat.sub_zero, List.getD_eq_getElem?_getD, List.getElem?_replicate, Option.getD_some]
    simp
  · simp [bufStored, bs24, Mem.setBytes, bufBlk, hi]

theorem likeR_mH : LikeR mH hugeH := memD_likeR bufBlk_ok
theorem likeR_mB : LikeR mB smallH := memD_likeR bufBlk_ok
theorem likeR_mG : LikeR mG hugeH := memD_likeR fun _ h => nomatch h

/-- **`mH` is a well-formed memory** (`MInv`): every block is below
`next`, the live ones have not died, and placing `huge` past the bound
is consistent. -/
theorem mH_minv : MInv mH where
  bounded b hb := likeR_mH.big b hb
  died b blk h hal := by
    rcases b with _ | _ | _ | _ | b <;> simp [mH, memD] at h <;> subst h <;> simp_all [sBlk, bufBlk, savedH, hugeH]
  consistent := ⟨_, memD_consistent rfl rfl rfl rfl hugeH_fits (by decide) (by decide : 0x2001 ≤ Mem.addrBound)⟩

/-- **`mH` has no bounded placement**: `huge` would have to be at 64,
over `s`. -/
theorem mH_no_bounded : ¬ ∃ pl, Mem.Consistent mH pl ∧ Mem.Bounded mH pl := by
  rintro ⟨pl, hc, hb⟩
  have h3 := hb 3 hugeH rfl
  obtain ⟨hal, hpos, -, -⟩ := hc.1 3 hugeH rfl
  have h0 := (hc.1 0 sBlk rfl).2.2.2 64 rfl
  have := hc.2.1 3 0 hugeH sBlk (by decide) rfl rfl trivial (by simp [Mem.lifetimesOverlap, sBlk, hugeH])
  simp [hugeH, sBlk, Mem.addrBound] at h3 hal this
  omega

theorem likeR_update1 {m : Mem} {d r : Block} (hm : LikeR m d) (hr : r.shared = true)
    (hf : ∀ i p j, r.contents i ≠ .frag p j) : LikeR (m.update 1 r) d :=
  ⟨by simp [Mem.update, hm.b0], by simp [Mem.update, hm.b2], by simp [Mem.update, hm.b3],
    fun b hb => by simp [Mem.update, show b ≠ 1 by omega, hm.big b hb],
    fun r' h => by simp [Mem.update] at h; subst h; exact ⟨hr, hf⟩⟩

theorem likeR_update3 {m : Mem} {d d' : Block} (hm : LikeR m d) : LikeR (m.update 3 d') d' :=
  ⟨by simp [Mem.update, hm.b0], by simp [Mem.update, hm.b2], by simp [Mem.update],
    fun b hb => by simp [Mem.update, show b ≠ 3 by omega, hm.big b hb],
    fun r' h => hm.b1 r' (by simpa [Mem.update] using h)⟩

/-- The only shared fragment of such a memory is `saved`'s. -/
theorem likeR_sharedFrag {m : Mem} {d : Block} (hm : LikeR m d) (hd : d.alive = false) {p : Ptr}
    (h : m.SharedFrag p) : p = .blk 3 0 .whole := by
  obtain ⟨a, b, blk, base, i, ⟨hb, hal, ho, -⟩, hc⟩ := h
  rcases b with _ | _ | _ | _ | b
  · rw [hm.b0] at hb; cases hb; simp [sBlk, Block.isObject] at ho
  · exact absurd hc ((hm.b1 _ hb).2 _ _ _)
  · rw [hm.b2] at hb; cases hb; simp only [savedH] at hc; injection hc with h1; exact h1.symm
  · rw [hm.b3] at hb; cases hb; rw [hd] at hal; cases hal
  · rw [hm.big _ (by omega)] at hb; cases hb

theorem likeR_savedAt {m : Mem} {d : Block} (hm : LikeR m d) : m.SharedAt 0x2000 2 savedH 0x2000 :=
  ⟨hm.b2, rfl, rfl, rfl, rfl, by decide, by decide⟩

theorem likeR_sharedFrag_mk {m : Mem} {d : Block} (hm : LikeR m d) : m.SharedFrag (.blk 3 0 .whole) :=
  ⟨0x2000, 2, savedH, 0x2000, 0, likeR_savedAt hm, rfl⟩

/-- Every live block of such a memory is shared. -/
theorem likeR_alive_shared {m : Mem} {d : Block} (hm : LikeR m d) (hd : d.alive = false) {b : BlockId}
    {blk : Block} (hb : m.blocks b = some blk) (hal : blk.alive = true) : blk.shared = true := by
  rcases b with _ | _ | _ | _ | b
  · rw [hm.b0] at hb; cases hb; rfl
  · exact (hm.b1 _ hb).1
  · rw [hm.b2] at hb; cases hb; rfl
  · rw [hm.b3] at hb; cases hb; rw [hd] at hal; cases hal
  · rw [hm.big _ (by omega)] at hb; cases hb

/-- So a sharing closure shares nothing. -/
theorem likeR_expose_done {m : Mem} {d : Block} (hm : LikeR m d) (hd : d.alive = false) (vs : List Val) :
    m.ExposeClosure vs m :=
  .done fun _ blk hR hb => by
    obtain ⟨blk', hb', hal⟩ := hR.1
    rw [hb] at hb'; cases hb'
    exact likeR_alive_shared hm hd hb hal

theorem likeR_expose_eq {m m₃ : Mem} {d : Block} (hm : LikeR m d) (hd : d.alive = false) {vs : List Val}
    (h : m.ExposeClosure vs m₃) : m₃ = m := by
  cases h with
  | done => rfl
  | step hs _ =>
    cases hs with
    | mk hr hb hsh _ =>
      obtain ⟨blk', hb', hal⟩ := hr.1
      rw [hb] at hb'; cases hb'
      rw [likeR_alive_shared hm hd hb hal] at hsh; cases hsh

/-- **No resolution exists where block 3 is `huge`**: its one bounded
address is `s`'s (`Mem.DeadAddr`). -/
theorem huge_no_reveal {m : Mem} (hm : LikeR m hugeH) : ¬ ∃ m', m.RevealShared m' := by
  rintro ⟨m', h⟩
  cases h with
  | done hres =>
    have := hres _ (likeR_sharedFrag_mk hm) 3 0 .whole hugeH rfl hm.b3
    simp [hugeH] at this
  | step hf hd _ =>
    obtain rfl := likeR_sharedFrag hm rfl hf
    change Mem.RevealDead m (.blk 3 0 .whole) _ at hd
    cases hd with
    | known hb _ ha => rw [hm.b3] at hb; cases hb; simp [hugeH] at ha
    | none hb => rw [hm.b3] at hb; cases hb
    | other hne => exact absurd rfl (hne _ _ _)
    | fresh hb _ _ hv =>
      rw [hm.b3] at hb; cases hb
      obtain ⟨hal, hpos, hle, pl, ⟨hc, -⟩, hpl⟩ := hv
      have h0 := (hc.1 0 sBlk hm.b0).2.2.2 64 rfl
      have := hc.2.1 3 0 hugeH sBlk (by decide) hm.b3 hm.b0 trivial (by simp [Mem.lifetimesOverlap, sBlk, hugeH])
      simp [hugeH, sBlk, Mem.addrBound] at hal hle this
      omega
  | live hf hq hv _ =>
    obtain rfl := likeR_sharedFrag hm rfl hf
    cases hq
    cases hv with
    | known hb hal => rw [hm.b3] at hb; cases hb; simp [hugeH] at hal
    | fresh hb hal => rw [hm.b3] at hb; cases hb; simp [hugeH] at hal

/-- Such a memory with block 3 placed is resolved. -/
theorem likeR_resolved {m : Mem} {d : Block} (hm : LikeR m d) (hd : d.alive = false) (ha : d.addr.isSome = true) :
    m.SharedResolved := by
  intro p hp b off _ blk hn hb
  obtain rfl := likeR_sharedFrag hm hd hp
  cases hn
  rw [hm.b3] at hb; cases hb; exact ha

/-- Every resolution where block 3 is `small` places it at an address
`Mem.DeadAddr` allows. -/
theorem small_reveal_every {m m₄ : Mem} (hm : LikeR m smallH) (h : m.RevealShared m₄) :
    ∃ a, m.DeadAddr 3 smallH a ∧ m₄ = m.update 3 { smallH with addr := some a } := by
  cases h with
  | done hr =>
    have := hr _ (likeR_sharedFrag_mk hm) 3 0 .whole smallH rfl hm.b3
    simp [smallH, hugeH] at this
  | step hf hd hr =>
    obtain rfl := likeR_sharedFrag hm rfl hf
    change Mem.RevealDead m (.blk 3 0 .whole) _ at hd
    cases hd with
    | known hb _ ha => rw [hm.b3] at hb; cases hb; simp [smallH, hugeH] at ha
    | none hb => rw [hm.b3] at hb; cases hb
    | other hne => exact absurd rfl (hne _ _ _)
    | fresh hb _ _ hv =>
      rw [hm.b3] at hb; cases hb
      exact ⟨_, hv, hr.eq_of_resolved (likeR_resolved (likeR_update3 hm) rfl rfl)⟩
  | live hf hq hv _ =>
    obtain rfl := likeR_sharedFrag hm rfl hf
    cases hq
    cases hv with
    | known hb hal => rw [hm.b3] at hb; cases hb; simp [smallH, hugeH] at hal
    | fresh hb hal => rw [hm.b3] at hb; cases hb; simp [smallH, hugeH] at hal

/-- In such a memory with `small` placed at `a`, every snapshot gives
`saved` the low byte of `a`. -/
theorem placed_snap {m : Mem} {a : Nat} (hm : LikeR m { smallH with addr := some a })
    {s : Nat → Option (BitVec 8)} (h : m.SnapOK s) : s 0x2000 = some ((bytesOfInt 8 a).getD 0 0) := by
  obtain ⟨v, hv, hw⟩ := h _ _ _ _ (likeR_savedAt hm)
  rw [hv, hw ((bytesOfInt 8 a).getD 0 0) (by simp [savedH, Mem.intByte, Mem.norm, Mem.fragAddr, hm.b3])]

/-! ### The steps' premises -/

/-- `struct t` has no padding. -/
theorem t_nopad (o : Nat) : ¬ PadAt T comps #[] (.composite 0) o := by
  intro h
  cases h with
  | @comp c d o hd hlt _ hp =>
    obtain rfl : d = tComp := Option.some.inj (hd.symm.trans rfl)
    have hlt' : o < 24 := hlt
    by_cases h8 : o < 8
    · have := hp (mLong "a" 0) (by simp [tComp])
        ⟨Nat.zero_le _, fun s hs => by obtain rfl : s = 8 := Option.some.inj (hs.symm.trans rfl); dsimp only [mLong]; omega⟩
      cases this
    · by_cases h16 : o < 16
      · have := hp (mLong "b" 8) (by simp [tComp])
          ⟨by dsimp only [mLong]; omega, fun s hs => by obtain rfl : s = 8 := Option.some.inj (hs.symm.trans rfl); dsimp only [mLong]; omega⟩
        cases this
      · have := hp (mLong "c" 16) (by simp [tComp])
          ⟨by dsimp only [mLong]; omega, fun s hs => by obtain rfl : s = 8 := Option.some.inj (hs.symm.trans rfl); dsimp only [mLong]; omega⟩
        cases this

theorem padStore_bs24 :
    PadStore LS.target (LS.comps aS.unit) (LS.enums aS.unit) aS.fn.type.ret.ty bs24 bs24 :=
  SemTestsStructAbi.padStore_refl (SemTestsStructAbi.laidOut_flat rfl rfl) fun _ hb => ⟨0, List.eq_of_mem_replicate hb⟩

theorem objSize_t : objSize LS.target (LS.comps aS.unit) (LS.enums aS.unit) aS.fn.type.ret.ty = some 24 := rfl
theorem objAlign_t : objAlign LS.target (LS.comps aS.unit) (LS.enums aS.unit) aS.fn.type.ret.ty = some 8 := rfl
theorem resDest_aS : aS.resDest = some (.blk 1 0 .whole) := rfl
theorem not_noreturn : ¬ LS.NoreturnFn aS.fn := by
  rintro (h | ⟨h, -⟩) <;> exact absurd h (by decide)

theorem aligned_buf {m : Mem} (hb : m.blocks 1 = some bufBlk) : m.Aligned (.blk 1 0 .whole) 8 :=
  SemTestsVarargs.aligned_of hb (by decide) (by decide)

/-- The store of the result into `bufBlk`. -/
theorem store_bs24 {m : Mem} (hb : m.blocks 1 = some bufBlk) :
    m.StoreAgg 24 8 (.blk 1 0 .whole) bs24 1 0 (m.update 1 bufStored) :=
  .mk (.blk hb rfl rfl (by decide) (aligned_buf hb)) hb (Block.writableBytes_of_constFree rfl rfl 0 24) rfl

/-- And it is the only store. -/
theorem store_inv {m m₁ : Mem} {bs : List AByte} {b off : Nat} (hb : m.blocks 1 = some bufBlk)
    (h : m.StoreAgg 24 8 (.blk 1 0 .whole) bs b off m₁) : m₁ = m.update 1 (Mem.setBytes bufBlk 0 bs) := by
  cases h with
  | mk hr hb' _ _ =>
    change Mem.Resolve m (.blk 1 0 .whole) _ _ _ _ at hr
    cases hr with
    | blk => rw [hb] at hb'; cases hb'; rfl

/-- No store where there is no block 1. -/
theorem store_none {m m₁ : Mem} {n al : Nat} {bs : List AByte} {b off : Nat} (hb : m.blocks 1 = none) :
    ¬ m.StoreAgg n al (.blk 1 0 .whole) bs b off m₁ := by
  intro h
  cases h with
  | mk hr _ _ _ =>
    change Mem.Resolve m (.blk 1 0 .whole) _ _ _ _ at hr
    cases hr with
    | blk hb' => rw [hb] at hb'; cases hb'

/-- Integer bytes hold no fragment: exposing them changes nothing. -/
theorem exposeFrags_bs24 (m : Mem) : m.ExposeFrags bs24 m := by
  simp only [bs24]
  generalize 24 = n
  induction n with
  | zero => exact .nil
  | succ n ih => exact .other (fun _ _ h => by cases h) ih

theorem exposeFrags_bs24_eq {m m' : Mem} (h : m.ExposeFrags bs24 m') : m' = m := by
  have hi : ∀ b ∈ bs24, ∃ v, b = .int v := fun b hb => ⟨0, List.eq_of_mem_replicate hb⟩
  generalize bs24 = bs at h hi
  induction h with
  | nil => rfl
  | fragLive => obtain ⟨_, h⟩ := hi _ List.mem_cons_self; cases h
  | fragDead => obtain ⟨_, h⟩ := hi _ List.mem_cons_self; cases h
  | other _ _ ih => exact ih fun b hb => hi b (List.mem_cons_of_mem _ hb)

/-- The conversion of the result object's address (`ToAbi.ptr`): block
1 is at 4096, so its exposure only sets `exposed`. -/
theorem toAbi_at {m : Mem} {r : Block} {q : QualType} (hb : m.blocks 1 = some r) (ha : r.addr = some 4096)
    (hal : r.alive = true) :
    ToAbi LS.target (LS.comps aS.unit) (LS.enums aS.unit) m (.pointer q) (.ptr (.blk 1 0 .whole))
      (m.update 1 { r with exposed := true }) (.mk 64 (BitVec.ofNat 64 (4096 + 0))) :=
  .ptr ⟨_, hb, hal⟩ (.blk hb (Nat.zero_le _) (.mk (.known hb hal ha) hb))

theorem toAbi_inv {m m₂ : Mem} {r : Block} {q : QualType} {v : AbiVal} (hb : m.blocks 1 = some r)
    (ha : r.addr = some 4096)
    (h : ToAbi LS.target (LS.comps aS.unit) (LS.enums aS.unit) m (.pointer q) (.ptr (.blk 1 0 .whole)) m₂ v) :
    m₂ = m.update 1 { r with exposed := true } ∧ v = .mk 64 (BitVec.ofNat 64 (4096 + 0)) := by
  cases h with
  | ptr _ hp =>
    change m.PtrToInt (.blk 1 0 .whole) _ _ at hp
    cases hp with
    | blk hb' _ he =>
      rw [hb] at hb'; cases hb'
      cases he with
      | mk hr hb'' =>
        cases hr with
        | known hb3 _ ha' => rw [hb] at hb3; cases hb3; rw [ha] at ha'; cases ha'; rw [hb] at hb''; cases hb''; exact ⟨rfl, rfl⟩
        | fresh hb3 _ hna => rw [hb] at hb3; cases hb3; rw [ha] at hna; cases hna

theorem stored_blocks1 (m : Mem) : (m.update 1 bufStored).blocks 1 = some bufStored := by
  simp [Mem.update]

theorem likeR_stored {m : Mem} {d : Block} (hm : LikeR m d) :
    LikeR ((m.update 1 bufStored).update 1 { bufStored with exposed := true }) d :=
  likeR_update1 (likeR_update1 hm rfl bufStored_noFrag) rfl bufStored_noFrag

/-! ### The refusal -/

/-- **A return with a result object is refused** where the shared bytes
cannot be resolved (`Step.retOutMemRefused`): the store, the exposure of
the stored bytes, the address's conversion and the sharing closure all
succeed, and then the return refuses, with no event and no result given
back. -/
theorem retMem_refused (E : EnvSpec) (log : List Event) :
    Step LS E log (.ret (.agg bs24) .stop aS [] mH) none .refused :=
  Step.retOutMemRefused (f := fun _ => none) (fun _ _ _ _ _ h => by cases h) rfl rfl objSize_t objAlign_t padStore_bs24
    (store_bs24 (m := mH) rfl) (by rw [Mem.withAddrs_none]; exact exposeFrags_bs24 _) (toAbi_at (stored_blocks1 mH) rfl rfl)
    (likeR_expose_done (likeR_stored likeR_mH) rfl _) fun ⟨_, _, _, _, _, hef, hto, hc, hrs⟩ => by
      obtain rfl := exposeFrags_bs24_eq hef
      obtain ⟨rfl, rfl⟩ := toAbi_inv (r := bufStored) (by simp [Mem.update, bufStored]) rfl hto
      obtain rfl := likeR_expose_eq (likeR_stored likeR_mH) rfl hc
      exact huge_no_reveal (likeR_stored likeR_mH) ⟨_, hrs⟩

/-- **The refusal is that return's only step**: from a memory like `mH`
with the result object in place, it steps silently to `State.refused`
and nowhere else. -/
theorem retMem_only_refused {E : EnvSpec} {log : List Event} {m : Mem} (hm : LikeR m hugeH)
    (hb : m.blocks 1 = some bufBlk) {l : Option Event} {s' : State}
    (h : Step LS E log (.ret (.agg bs24) .stop aS [] m) l s') : l = none ∧ s' = .refused := by
  cases h with
  | retOut _ hd | retOutRefused _ hd | retOutUB _ hd | retOutShareUB _ hd => exact nomatch resDest_aS.symm.trans hd
  | retNoreturnUB h => exact absurd h not_noreturn
  | retOutMemRefused => exact ⟨rfl, rfl⟩
  | retOutMem _ hd hv hn hal hps hst hef hto hc hrs =>
    rw [resDest_aS] at hd; cases hd; cases hv
    rw [objSize_t] at hn; cases hn; rw [objAlign_t] at hal; cases hal
    obtain rfl := SemTestsStructAbi.padStore_noPad_eq t_nopad hps
    obtain rfl := store_inv hb hst
    obtain rfl := exposeFrags_bs24_eq hef
    obtain ⟨rfl, rfl⟩ := toAbi_inv (r := bufStored) (by simp [Mem.update, bufStored]) rfl hto
    obtain rfl := likeR_expose_eq (likeR_stored hm) rfl hc
    exact absurd ⟨_, hrs⟩ (huge_no_reveal (likeR_stored hm))
  | retOutMemShareUB _ hd hv hn hal hps hst hne =>
    rw [resDest_aS] at hd; cases hd; cases hv
    rw [objSize_t] at hn; cases hn; rw [objAlign_t] at hal; cases hal
    obtain rfl := SemTestsStructAbi.padStore_noPad_eq t_nopad hps
    obtain rfl := store_inv hb hst
    exact absurd ⟨fun _ => none, _, _, _, _, by rw [Mem.withAddrs_none]; exact exposeFrags_bs24 _,
      toAbi_at (stored_blocks1 m) rfl rfl, likeR_expose_done (likeR_stored hm) rfl _⟩ hne
  | retOutMemGone _ hd _ hn hal hne =>
    rw [resDest_aS] at hd; cases hd
    rw [objSize_t] at hn; cases hn; rw [objAlign_t] at hal; cases hal
    exact absurd ⟨1, 0, bufBlk, .blk hb rfl rfl (by decide) (aligned_buf hb), hb, (Block.writableBytes_of_constFree rfl rfl 0 24)⟩ hne

/-- **The missing-result return state is refused too**
(`Step.retOutMemMissingRefused`): the state that falling through to the
closing `}` gives (`Step.nullStop`). -/
theorem retMemMissing_refused (E : EnvSpec) (log : List Event) :
    Step LS E log (.ret .void .stop aS [] mH) none .refused :=
  Step.retOutMemMissingRefused (f := fun _ => none) (fun _ _ _ _ _ h => by cases h) rfl
    (by rw [Mem.withAddrs_none]; exact likeR_expose_done likeR_mH rfl _)
    fun ⟨_, _, hc, hrs⟩ => by
      obtain rfl := likeR_expose_eq likeR_mH rfl hc
      exact huge_no_reveal likeR_mH ⟨_, hrs⟩

/-- **And only refused**, from any memory like `mH`, with or without the
result object. -/
theorem retMemMissing_only_refused {E : EnvSpec} {log : List Event} {m : Mem} (hm : LikeR m hugeH)
    {l : Option Event} {s' : State} (h : Step LS E log (.ret .void .stop aS [] m) l s') :
    l = none ∧ s' = .refused := by
  cases h with
  | retOut _ hd | retOutRefused _ hd | retOutUB _ hd | retOutShareUB _ hd => exact nomatch resDest_aS.symm.trans hd
  | retNoreturnUB h => exact absurd h not_noreturn
  | retOutMemMissingRefused => exact ⟨rfl, rfl⟩
  | retOutMemMissing _ _ hc hrs =>
    obtain rfl := likeR_expose_eq hm rfl hc
    exact absurd ⟨_, hrs⟩ (huge_no_reveal hm)
  | retOutMemMissingShareUB _ _ hne =>
    exact absurd ⟨fun _ => none, _, by rw [Mem.withAddrs_none]; exact likeR_expose_done hm rfl _⟩ hne
  | retOutMem _ _ hv => cases hv
  | retOutMemShareUB _ _ hv => cases hv
  | retOutMemRefused _ _ hv => cases hv
  | retOutMemGone _ _ hv => exact absurd rfl hv

/-- **The refusal is a fault, not undefined behaviour**, in the open
semantics. -/
theorem retMem_refused_fault (E : EnvSpec) (log : List Event) :
    (openLTS LS E).step (.ret (.agg bs24) .stop aS [] mH, log) none (.refused, log) ∧
      (openLTS LS E).fault (.refused, log) ∧ ¬ (openLTS LS E).ub (.refused, log) :=
  ⟨⟨retMem_refused E log, by simp⟩, trivial, id⟩

/-! ### Never undefined -/

/-- **The return with a result object is never undefined**, from a
memory like `mH` or like `mB` (any dead block 3) with the result object
in place, with any label: there is room for the result
(`Step.retOutMemGone` does not apply), and the store has already
succeeded at the memory itself; after it, the empty choice of addresses
(`f = fun _ => none`) witnesses the exposure of the stored bytes, the
address's conversion and the sharing closure, so the premise of
`Step.retOutMemShareUB`, that no choice gives them, fails.
Where the shared bytes then cannot be resolved (`mH`) the return is
refused (`retMem_only_refused`), where they can (`mB`) it takes
`Step.retOutMem` (`retMem_resolved_step`). -/
theorem retMem_never_wrong {E : EnvSpec} {log : List Event} {m : Mem} {d : Block} (hm : LikeR m d)
    (hd : d.alive = false) (hb : m.blocks 1 = some bufBlk) {l : Option Event} :
    ¬ Step LS E log (.ret (.agg bs24) .stop aS [] m) l .wrong := by
  intro h
  cases h with
  | retOutUB _ hd' | retOutShareUB _ hd' => exact nomatch resDest_aS.symm.trans hd'
  | retNoreturnUB h => exact absurd h not_noreturn
  | retOutMemShareUB _ hd' hv hn hal hps hst hne =>
    rw [resDest_aS] at hd'; cases hd'; cases hv
    rw [objSize_t] at hn; cases hn; rw [objAlign_t] at hal; cases hal
    obtain rfl := SemTestsStructAbi.padStore_noPad_eq t_nopad hps
    obtain rfl := store_inv hb hst
    exact hne ⟨fun _ => none, _, _, _, _, by rw [Mem.withAddrs_none]; exact exposeFrags_bs24 _,
      toAbi_at (stored_blocks1 m) rfl rfl, likeR_expose_done (likeR_stored hm) hd _⟩

example : ∀ {E : EnvSpec} {log : List Event} {l : Option Event},
    ¬ Step LS E log (.ret (.agg bs24) .stop aS [] mH) l .wrong ∧
      ¬ Step LS E log (.ret (.agg bs24) .stop aS [] mB) l .wrong :=
  ⟨retMem_never_wrong likeR_mH rfl rfl, retMem_never_wrong likeR_mB rfl rfl⟩

/-! ### Undefined: a fragment past its block's end -/

/-- The 24 bytes of a returned `struct t` whose first byte is fragment 0
of a pointer 5 bytes into the live 1-byte `saved`, past its end. -/
def bsPast : List AByte := .frag (.blk 2 5 .whole) 0 :: List.replicate 23 (.int 0)

theorem padStore_bsPast :
    PadStore LS.target (LS.comps aS.unit) (LS.enums aS.unit) aS.fn.type.ret.ty bsPast bsPast :=
  ⟨SemTestsStructAbi.laidOut_flat rfl rfl, rfl, fun i _ _ h1 h2 =>
    .inl ⟨by rw [h1] at h2; exact (Option.some.inj h2).symm, fun hp => absurd hp (t_nopad i)⟩⟩

/-- The store of those bytes into `bufBlk`. -/
theorem store_bsPast {m : Mem} (hb : m.blocks 1 = some bufBlk) :
    m.StoreAgg 24 8 (.blk 1 0 .whole) bsPast 1 0 (m.update 1 (Mem.setBytes bufBlk 0 bsPast)) :=
  .mk (.blk hb rfl rfl (by decide) (aligned_buf hb)) hb (Block.writableBytes_of_constFree rfl rfl 0 24) rfl

/-- **No choice of addresses exposes them**: the fragment's pointer is
to a live block, so it must convert to an integer (`PtrToInt`), whose
offset check (`off ≤ size`) fails; recording addresses cannot change a
block's size or liveness. -/
theorem bsPast_no_expose {m : Mem} (hb2 : m.blocks 2 = some savedH) (f : BlockId → Option Nat) (m' : Mem) :
    ¬ (m.withAddrs f).ExposeFrags bsPast m' := by
  have hb2' : (m.withAddrs f).blocks 2 = some { savedH with addr := savedH.addr <|> f 2 } := by
    simp [Mem.withAddrs, hb2]
  intro h
  cases h with
  | fragLive _ hp _ =>
    change (m.withAddrs f).PtrToInt (.blk 2 5 .whole) _ _ at hp
    cases hp with
    | blk hb hoff _ => rw [hb2'] at hb; cases hb; simp [savedH] at hoff
  | fragDead hnl _ _ =>
    exact hnl (show (m.withAddrs f).isAlive 2 by simp [Mem.isAlive, hb2', savedH])
  | other hne _ => exact hne _ _ rfl

/-- **A return of those bytes is undefined**, silently, from `mB`, whose
dead block can be placed (`Step.retOutMemShareUB`) ... -/
theorem retPast_wrong (E : EnvSpec) (log : List Event) :
    Step LS E log (.ret (.agg bsPast) .stop aS [] mB) none .wrong :=
  Step.retOutMemShareUB (fun _ _ _ _ _ h => by cases h) rfl rfl objSize_t objAlign_t padStore_bsPast
    (store_bsPast rfl) fun ⟨f, m₁', _, _, _, hx, _⟩ => bsPast_no_expose (by simp [Mem.update, mB, memD]) f m₁' hx

/-- ... and is not refused: the placement refusal
(`Step.retOutMemRefused`) asks for the exposure at some choice. -/
theorem retPast_not_refused {E : EnvSpec} {log : List Event} {l : Option Event} :
    ¬ Step LS E log (.ret (.agg bsPast) .stop aS [] mB) l .refused := by
  intro h
  cases h with
  | retOutRefused _ hd => exact nomatch resDest_aS.symm.trans hd
  | retOutMemRefused _ hd hv hn hal hps hst hx =>
    rw [resDest_aS] at hd; cases hd; cases hv
    rw [objSize_t] at hn; cases hn; rw [objAlign_t] at hal; cases hal
    obtain rfl := SemTestsStructAbi.padStore_noPad_eq t_nopad hps
    obtain rfl := store_inv rfl hst
    exact bsPast_no_expose (by simp [Mem.update, mB, memD]) _ _ hx

/-- **Every step of that return is a silent `.wrong`**, with any label:
it cannot return normally, refuse, or be the environment's violation. -/
theorem retPast_only_wrong {E : EnvSpec} {log : List Event} {l : Option Event} {s' : State}
    (h : Step LS E log (.ret (.agg bsPast) .stop aS [] mB) l s') : l = none ∧ s' = .wrong := by
  have hb : mB.blocks 1 = some bufBlk := rfl
  have hb2 : (mB.update 1 (Mem.setBytes bufBlk 0 bsPast)).blocks 2 = some savedH := by simp [Mem.update, mB, memD]
  cases h with
  | retOut _ hd | retOutRefused _ hd | retOutUB _ hd | retOutShareUB _ hd => exact nomatch resDest_aS.symm.trans hd
  | retNoreturnUB h => exact absurd h not_noreturn
  | retOutMemShareUB => exact ⟨rfl, rfl⟩
  | retOutMem _ hd hv hn hal hps hst hef =>
    rw [resDest_aS] at hd; cases hd; cases hv
    rw [objSize_t] at hn; cases hn; rw [objAlign_t] at hal; cases hal
    obtain rfl := SemTestsStructAbi.padStore_noPad_eq t_nopad hps
    obtain rfl := store_inv hb hst
    exact absurd (by rw [Mem.withAddrs_none]; exact hef) (bsPast_no_expose hb2 (fun _ => none) _)
  | retOutMemRefused _ hd hv hn hal hps hst hx =>
    rw [resDest_aS] at hd; cases hd; cases hv
    rw [objSize_t] at hn; cases hn; rw [objAlign_t] at hal; cases hal
    obtain rfl := SemTestsStructAbi.padStore_noPad_eq t_nopad hps
    obtain rfl := store_inv hb hst
    exact absurd hx (bsPast_no_expose hb2 _ _)
  | retOutMemGone _ hd _ hn hal hne =>
    rw [resDest_aS] at hd; cases hd
    rw [objSize_t] at hn; cases hn; rw [objAlign_t] at hal; cases hal
    exact absurd ⟨1, 0, bufBlk, .blk hb rfl rfl (by decide) (aligned_buf hb), hb, (Block.writableBytes_of_constFree rfl rfl 0 24)⟩ hne

/-! ### The resolution -/

/-- A snapshot of the fixture with `small` at `0x3004`. -/
def snapB : Nat → Option (BitVec 8) := fun x =>
  if x = 0x2000 then some 0x04 else if 4096 ≤ x ∧ x < 4120 then some 0 else none

theorem snapB_ok {m : Mem} {r : Block} (hm : LikeR m { smallH with addr := some 0x3004 })
    (h1 : m.blocks 1 = some r) (ha : r.addr = some 4096) (hs : r.size = 24)
    (hc : ∀ i, r.contents i = .int 0 ∨ r.contents i = .undef) : m.SnapOK snapB := by
  rintro a b blk base ⟨hb, hal, ho, -, hadr, hlo, hhi⟩
  rcases b with _ | _ | _ | _ | b
  · rw [hm.b0] at hb; cases hb; simp [sBlk, Block.isObject] at ho
  · rw [h1] at hb; cases hb; rw [ha] at hadr; cases hadr; rw [hs] at hhi
    refine ⟨0, by simp [snapB, show a ≠ 0x2000 by omega, hlo, hhi], fun w hw => ?_⟩
    rcases hc (a - 4096) with h | h <;> rw [h] at hw <;> simp [Mem.intByte] at hw
    exact hw
  · rw [hm.b2] at hb; cases hb
    simp only [savedH, Option.some.injEq] at hadr hhi; subst hadr
    obtain rfl : a = 0x2000 := by omega
    refine ⟨0x04, rfl, fun w hw => ?_⟩
    simp [savedH, Mem.intByte, Mem.norm, Mem.fragAddr, hm.b3] at hw
    rw [← hw]; decide
  · rw [hm.b3] at hb; cases hb; cases hal
  · rw [hm.big _ (by omega)] at hb; cases hb

theorem mB_consistent (r : Block) (ha : r.addr = some 4096) (hs : r.size = 24) (hal : r.align = 8) :
    Mem.Consistent (memD (some r) smallH) (plD 0x3004) ∧ Mem.Bounded (memD (some r) smallH) (plD 0x3004) := by
  refine ⟨memD_consistent ha hs hal rfl smallH_fits (by decide) (by decide), fun b blk h => ?_⟩
  rcases b with _ | _ | _ | _ | b <;> simp [memD] at h <;> subst h <;>
    simp [plD, sBlk, savedH, smallH, hugeH, hs, Mem.addrBound]

theorem memD_update3 (r : Option Block) (d d' : Block) : (memD r d).update 3 d' = memD r d' := by
  simp only [Mem.update, memD]
  congr 1
  funext b
  by_cases h3 : b = 3 <;> simp [h3]

theorem stored_eq : ((mB.update 1 bufStored).update 1 { bufStored with exposed := true }) =
    memD (some bufStored) smallH := by
  simp only [Mem.update, mB, memD]
  congr 1
  funext b
  by_cases h1 : b = 1 <;> simp [h1]
  rfl

/-- The resolution of a memory of the fixture with `small` at `0x3004`. -/
theorem small_reveal {r : Block} (ha : r.addr = some 4096) (hs : r.size = 24) (hal : r.align = 8)
    (hr : r.shared = true ∧ ∀ i p j, r.contents i ≠ .frag p j) :
    (memD (some r) smallH).RevealShared (memD (some r) { smallH with addr := some 0x3004 }) := by
  have hm : LikeR (memD (some r) smallH) smallH := memD_likeR fun _ h => by cases h; exact hr
  rw [← memD_update3 (some r) smallH { smallH with addr := some 0x3004 }]
  have hc := mB_consistent r ha hs hal
  exact .step (likeR_sharedFrag_mk hm)
    (.fresh hm.b3 rfl rfl ⟨by decide, by decide, by simp [plD, smallH, hugeH, Mem.addrBound], _,
      Mem.placement_of_bounded hc.1 hc.2, rfl⟩)
    (.done (likeR_resolved (likeR_update3 (d' := { smallH with addr := some 0x3004 }) hm) rfl rfl))

/-- **A return with a result object resolves `saved`'s byte** where
`small` can be placed: the event gives back the address, and its
snapshot gives `saved` the low byte of `small`'s address. -/
theorem retMem_resolved_step (E : EnvSpec) (log : List Event) :
    ∃ s', Step LS E log (.ret (.agg bs24) .stop aS [] mB)
      (some (.retOut (some (.mk 64 (BitVec.ofNat 64 (4096 + 0)))) snapB)) s' := by
  have hto := toAbi_at (q := aS.fn.type.ret) (stored_blocks1 mB) rfl rfl
  have hrv : ((mB.update 1 bufStored).update 1 { bufStored with exposed := true }).RevealShared
      (memD (some bufStored) { smallH with addr := some 0x3004 }) := by
    rw [stored_eq]; exact small_reveal rfl rfl rfl ⟨rfl, bufStored_noFrag⟩
  refine ⟨_, .retOutMem (fun _ _ _ _ _ h => by cases h) rfl rfl objSize_t objAlign_t padStore_bs24
    (store_bs24 (m := mB) rfl) (exposeFrags_bs24 _) hto (likeR_expose_done (likeR_stored likeR_mB) rfl _) hrv
    (snapB_ok (memD_likeR fun _ h => by cases h; exact ⟨rfl, bufStored_noFrag⟩) rfl rfl rfl fun i => ?_)⟩
  by_cases hi : i < 24
  · left
    simp only [bufStored, bs24, Mem.setBytes, Nat.zero_le, true_and, List.length_replicate, Nat.zero_add, hi,
      ↓reduceIte, Nat.sub_zero, List.getD_eq_getElem?_getD, List.getElem?_replicate, Option.getD_some]
  · right; simp [bufStored, bs24, Mem.setBytes, bufBlk, hi]

/-- **Every return of the result from `mB` gives back the address,
stores the bytes, and agrees with the waiting memory on `saved`**: the
event's snapshot gives `saved` the low byte of the address the waiting
memory records for `small`. -/
theorem retMem_resolved_every {E : EnvSpec} {log : List Event} {r : Option AbiVal} {sn : Snapshot} {s' : State}
    (h : Step LS E log (.ret (.agg bs24) .stop aS [] mB) (some (.retOut r sn)) s') :
    r = some (.mk 64 (BitVec.ofNat 64 (4096 + 0))) ∧ ∃ a m', s' = .wait [] m' ∧
      m'.blocks 1 = some bufStored ∧ Mem.getBytes bufStored 0 24 = bs24 ∧
      m'.blocks 3 = some { smallH with addr := some a } ∧ sn 0x2000 = some ((bytesOfInt 8 a).getD 0 0) := by
  cases h with
  | retOut _ hd => exact nomatch resDest_aS.symm.trans hd
  | retOutMem _ hd hv hn hal hps hst hef hto hc hrs hsn =>
    rw [resDest_aS] at hd; cases hd; cases hv
    rw [objSize_t] at hn; cases hn; rw [objAlign_t] at hal; cases hal
    obtain rfl := SemTestsStructAbi.padStore_noPad_eq t_nopad hps
    obtain rfl := store_inv rfl hst
    obtain rfl := exposeFrags_bs24_eq hef
    obtain ⟨rfl, rfl⟩ := toAbi_inv (r := bufStored) (by simp [Mem.update, bufStored]) rfl hto
    obtain rfl := likeR_expose_eq (likeR_stored likeR_mB) rfl hc
    obtain ⟨a, -, rfl⟩ := small_reveal_every (likeR_stored likeR_mB) hrs
    refine ⟨rfl, a, _, rfl, by simp [Mem.update]; rfl, by decide, by simp [Mem.update], ?_⟩
    exact placed_snap (likeR_update3 (likeR_stored likeR_mB)) hsn

/-- **A missing-result return from `mB` resolves `saved`'s byte** too,
whatever INTEGER bits it gives. -/
theorem retMemMissing_resolved_step (E : EnvSpec) (log : List Event) (w : BitVec 64) :
    ∃ s', Step LS E log (.ret .void .stop aS [] mB) (some (.retOut (some (.mk 64 w)) snapB)) s' :=
  ⟨_, .retOutMemMissing (fun _ _ _ _ _ h => by cases h) rfl (likeR_expose_done likeR_mB rfl _)
    (small_reveal rfl rfl rfl ⟨rfl, fun _ _ _ h => by cases h⟩)
    (snapB_ok (memD_likeR bufBlk_ok) rfl rfl rfl fun _ => .inr rfl)⟩

/-- **Every missing-result return from `mB` keeps the result object's
bytes and agrees with the waiting memory on `saved`.** -/
theorem retMemMissing_resolved_every {E : EnvSpec} {log : List Event} {r : Option AbiVal} {sn : Snapshot}
    {s' : State} (h : Step LS E log (.ret .void .stop aS [] mB) (some (.retOut r sn)) s') :
    ∃ a m', s' = .wait [] m' ∧ m'.blocks 1 = some bufBlk ∧
      m'.blocks 3 = some { smallH with addr := some a } ∧ sn 0x2000 = some ((bytesOfInt 8 a).getD 0 0) := by
  cases h with
  | retOut _ hd => exact nomatch resDest_aS.symm.trans hd
  | retOutMem _ _ hv => cases hv
  | retOutMemMissing _ _ hc hrs hsn =>
    obtain rfl := likeR_expose_eq likeR_mB rfl hc
    obtain ⟨a, -, rfl⟩ := small_reveal_every likeR_mB hrs
    exact ⟨a, _, rfl, by simp [Mem.update, mB, memD], by simp [Mem.update],
      placed_snap (likeR_update3 likeR_mB) hsn⟩

/-! ### Precedence: a result object gone and an unresolvable byte -/

/-- **With the result object gone, a return with a value is the
environment's violation** (`Step.retOutMemGone`), and nothing else,
though `saved`'s byte cannot be resolved either. -/
theorem gone_only_envWrong {E : EnvSpec} {log : List Event} {l : Option Event} {s' : State}
    (h : Step LS E log (.ret (.agg bs24) .stop aS [] mG) l s') : l = none ∧ s' = .envWrong := by
  cases h with
  | retOut _ hd | retOutRefused _ hd | retOutUB _ hd | retOutShareUB _ hd => exact nomatch resDest_aS.symm.trans hd
  | retNoreturnUB h => exact absurd h not_noreturn
  | retOutMem _ hd _ _ _ _ hst | retOutMemRefused _ hd _ _ _ _ hst | retOutMemShareUB _ hd _ _ _ _ hst =>
    rw [resDest_aS] at hd; cases hd; exact absurd hst (store_none rfl)
  | retOutMemGone => exact ⟨rfl, rfl⟩

theorem gone_envWrong' (E : EnvSpec) (log : List Event) :
    Step LS E log (.ret (.agg bs24) .stop aS [] mG) none .envWrong :=
  .retOutMemGone (fun _ _ _ _ _ h => nomatch h) rfl (fun h => nomatch h) objSize_t objAlign_t (by
    rintro ⟨b, off, blk, hr, hb, -⟩
    change Mem.Resolve mG (.blk 1 0 .whole) _ _ _ _ at hr
    cases hr with
    | blk hb' => cases hb')

/-- **Without a value, the return skips the store, and is refused**
(`Step.retOutMemMissingRefused`; only refused by
`retMemMissing_only_refused`). -/
theorem gone_missing_refused (E : EnvSpec) (log : List Event) :
    Step LS E log (.ret .void .stop aS [] mG) none .refused :=
  Step.retOutMemMissingRefused (f := fun _ => none) (fun _ _ _ _ _ h => by cases h) rfl
    (by rw [Mem.withAddrs_none]; exact likeR_expose_done likeR_mG rfl _)
    fun ⟨_, _, hc, hrs⟩ => by
      obtain rfl := likeR_expose_eq likeR_mG rfl hc
      exact huge_no_reveal likeR_mG ⟨_, hrs⟩

end VerifiedCC.C.SemTestsRetMemRefused
