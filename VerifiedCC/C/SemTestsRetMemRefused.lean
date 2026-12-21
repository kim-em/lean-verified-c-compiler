/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VerifiedCC.C.SemTestsRetMem
import VerifiedCC.C.SemTestsStructAbi

/-!
# Regression tests of the C semantics: the placement refusal at a return with a result object

Definitions-only tests that the two placement refusals of a return
to the environment with a result object fire (C2b of #267's
indeterminate-read fix, docs/design/CHOICE-ORACLE.md, section 10;
docs/C-SEMANTICS.md, *Restrictions*, 1). The returns are
`Step.retOutMem` and `Step.retOutMemMissing`, from Quake Q5 PR C1a-i.

The fixture is `SemTestsRetMem`'s function `s`, which returns a
`struct t` of 24 bytes in memory, with its result object
(`SemTestsRetMem.bufBlk`, block 1). Two blocks are added:
- `saved` (block 2) is shared and holds fragment 0 of a pointer to block 3.
- Block 3 is dead, has no address, and is as large as the address space.

So no `Mem.DeadAddr` exists for block 3, and the shared bytes cannot be
resolved (`Mem.RevealShared`):
* `retMem_refused`: a return of 24 zero bytes stores them, gives back
  the address, shares nothing new, and is refused
  (`Step.retOutMemRefused`);
* `retMemMissing_refused`: a definition that reached its closing `}` is
  refused too (`Step.retOutMemMissingRefused`);
* `retMem_refused_fault`: in the open semantics that state is a fault,
  not undefined behaviour.
-/

namespace VerifiedCC.C.SemTestsRetMemRefused

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTestsRetMem

/-- `saved`: one byte, shared at `0x1010`, holding fragment 0 of `&huge`. -/
def savedH : Block :=
  { size := 1, align := 1, contents := fun _ => .frag (.blk 3 0) 0, alive := true, addr := some 0x1010,
    exposed := true, born := 0, died := none, shared := true, kind := .object true, owner := .unit,
    volatile := [], ty := .unknown }

/-- `huge`: dead, with no address, as large as the address space. -/
def hugeH : Block :=
  { size := Mem.addrBound, align := 4, contents := fun _ => .int 0, alive := false, addr := none,
    exposed := false, born := 0, died := some 1, kind := .object true, owner := .unit, volatile := [],
    ty := .unknown }

/-- The memory of the return, given the result object `r` as block 1. -/
def memR (r : Block) : Mem :=
  mem fun b => if b = 0 then some sBlk else if b = 1 then some r else if b = 2 then some savedH
    else if b = 3 then some hugeH else none

/-- The memory before the store. -/
def mH : Mem := memR bufBlk

/-- The 24 zero bytes of the returned `struct t`. -/
def bs24 : List AByte := List.replicate 24 (.int 0)

/-- The result object after the store. -/
def bufStored : Block := Mem.setBytes bufBlk 0 bs24

/-- A memory of the fixture whose block 1 holds no fragment has no
resolution: `saved`'s fragment points into `huge`, which no address
fits. -/
theorem memR_no_reveal {r : Block} (hr : ∀ i p j, r.contents i ≠ .frag p j) :
    ¬ ∃ m', (memR r).RevealShared m' := by
  have hfrag : (memR r).SharedFrag (.blk 3 0) :=
    ⟨0x1010, 2, savedH, 0x1010, 0, ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩, rfl⟩
  have hshared : ∀ p, (memR r).SharedFrag p → p = .blk 3 0 := by
    rintro p ⟨a, b, blk, base, i, ⟨hb, hal, ho, -⟩, hc⟩
    rcases b with _ | _ | _ | _ | b
    · simp [memR, mem] at hb; subst hb; simp [sBlk, Block.isObject] at ho
    · simp [memR, mem] at hb; subst hb; exact absurd hc (hr _ _ _)
    · simp [memR, mem] at hb; subst hb
      simp only [savedH] at hc; injection hc with h1; exact h1.symm
    · simp [memR, mem] at hb; subst hb; simp [hugeH] at hal
    · simp [memR, mem] at hb
  rintro ⟨m', h⟩
  cases h with
  | done hres =>
    have := hres _ hfrag 3 0 hugeH rfl rfl rfl
    simp [hugeH] at this
  | step hf hd _ =>
    obtain rfl := hshared _ hf
    change Mem.RevealDead (memR r) (.blk 3 0) _ at hd
    cases hd with
    | known hb _ ha => simp [memR, mem] at hb; subst hb; simp [hugeH] at ha
    | none hb => simp [memR, mem] at hb
    | other hne => exact absurd rfl (hne _ _)
    | fresh hb _ _ hv =>
      simp [memR, mem] at hb; subst hb
      obtain ⟨-, hpos, hle, -⟩ := hv
      simp [hugeH] at hle
      omega

/-- Every live block of the fixture is shared, so a sharing closure
shares nothing. -/
theorem memR_expose_done {r : Block} (hr : r.shared = true) (vs : List Val) :
    (memR r).ExposeClosure vs (memR r) :=
  .done fun b blk hR hb => by
    obtain ⟨blk', hb', hal⟩ := hR.1
    rw [hb] at hb'; cases hb'
    rcases b with _ | _ | _ | _ | b
    · simp [memR, mem] at hb; subst hb; rfl
    · simp [memR, mem] at hb; subst hb; exact hr
    · simp [memR, mem] at hb; subst hb; rfl
    · simp [memR, mem] at hb; subst hb; simp [hugeH] at hal
    · simp [memR, mem] at hb

/-- The store of the result: the memory after it is `memR bufStored`. -/
theorem store_bs24 : mH.StoreAgg 24 8 (.blk 1 0) bs24 1 0 (memR bufStored) := by
  have h := Mem.StoreAgg.mk (m := mH) (n := 24) (al := 8) (p := .blk 1 0) (bs := bs24) (b := 1) (off := 0)
    (blk := bufBlk) (.blk rfl rfl rfl (by decide) (SemTestsVarargs.aligned_of rfl (by decide) (by decide)))
    rfl rfl rfl
  have he : (mH.commit (.blk 1 0) true).update 1 (Mem.setBytes bufBlk 0 bs24) = memR bufStored := by
    simp only [Mem.commit, Mem.update, memR, mH, mem, bufStored]
    congr 1
    funext b
    by_cases h1 : b = 1 <;> simp [h1]
  exact he ▸ h

theorem bufStored_noFrag : ∀ i p j, bufStored.contents i ≠ .frag p j := by
  intro i p j
  by_cases hi : i < 24
  · simp only [bufStored, bs24, Mem.setBytes, Nat.zero_le, true_and, List.length_replicate, Nat.zero_add, hi,
      ↓reduceIte, Nat.sub_zero, List.getD_eq_getElem?_getD, List.getElem?_replicate, Option.getD_some]
    simp
  · simp [bufStored, bs24, Mem.setBytes, bufBlk, hi]

/-- The returned bytes hold no fragment: exposing them changes nothing. -/
theorem exposeFrags_bs24 (m : Mem) : m.ExposeFrags bs24 m := by
  simp only [bs24]
  generalize 24 = n
  induction n with
  | zero => exact .nil
  | succ n ih => exact .other (fun _ _ h => by cases h) ih

/-- The address of the result object, given back (`ToAbi.ptr`): block 1
is exposed at 4096 already. -/
theorem toAbi_addr :
    ToAbi LS.target (LS.comps aS.unit) (LS.enums aS.unit) (memR bufStored) (.pointer aS.fn.type.ret) (.ptr (.blk 1 0))
      ((memR bufStored).update 1 { bufStored with exposed := true }) (.mk 64 (BitVec.ofNat 64 (4096 + 0))) :=
  .ptr ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl))

/-- Exposing an exposed block leaves the memory as it was. -/
theorem memR_expose_eq : (memR bufStored).update 1 { bufStored with exposed := true } = memR bufStored := by
  simp only [Mem.update, memR, mem]
  congr 1
  funext b
  by_cases h1 : b = 1 <;> simp [h1, bufStored, bufBlk, Mem.setBytes]

/-- **A return with a result object is refused** where the shared bytes
cannot be resolved (`Step.retOutMemRefused`): the store, the address and
the sharing closure all succeed first. -/
theorem retMem_refused (E : EnvSpec) (log : List Event) :
    Step LS E log (.ret (.agg bs24) .stop aS [] mH) none .refused := by
  have hto := toAbi_addr
  rw [memR_expose_eq] at hto
  exact .retOutMemRefused (fun _ _ _ _ _ h => by cases h) rfl rfl (by decide) (by decide)
    (SemTestsStructAbi.padStore_refl (SemTestsStructAbi.laidOut_flat rfl rfl)
      fun b hb => ⟨0, List.eq_of_mem_replicate hb⟩)
    store_bs24 (exposeFrags_bs24 _) hto (memR_expose_done rfl _) (memR_no_reveal bufStored_noFrag)

/-- **A definition with a result object that reached its closing `}` is
refused too** (`Step.retOutMemMissingRefused`). -/
theorem retMemMissing_refused (E : EnvSpec) (log : List Event) :
    Step LS E log (.ret .void .stop aS [] mH) none .refused :=
  .retOutMemMissingRefused (fun _ _ _ _ _ h => by cases h) rfl (memR_expose_done rfl _)
    (memR_no_reveal fun i p j => by simp [bufBlk])

/-- **The refusal is a fault, not undefined behaviour**, in the open
semantics. -/
theorem retMem_refused_fault (E : EnvSpec) (log : List Event) :
    (openLTS LS E).step (.ret (.agg bs24) .stop aS [] mH, log) none (.refused, log) ∧
      (openLTS LS E).fault (.refused, log) ∧ ¬ (openLTS LS E).ub (.refused, log) :=
  ⟨⟨retMem_refused E log, by simp⟩, trivial, id⟩

end VerifiedCC.C.SemTestsRetMemRefused
