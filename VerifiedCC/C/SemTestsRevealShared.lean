/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsLostFrag
import VerifiedCC.C.SemTestsStructAbi
import VerifiedCC.C.RevealSharedFacts
import VerifiedCC.C.SemTestsSnap

/-!
# Regression tests of the C semantics: the handovers' resolution of shared dead fragments

Definitions-only tests of `Mem.RevealShared` (part C2b of the
indeterminate-read fix, docs/design/CHOICE-ORACLE.md, section 10;
docs/C-SEMANTICS.md, *Pointers through bytes*, `c17-143`): at a return
to the environment (`Step.retOut`) the shared bytes' fragments of
pointers into dead blocks are resolved, by revealing those blocks'
addresses (`Mem.RevealDead`, `Mem.DeadAddr`), before the snapshot
(`Mem.SnapOK`) is taken; where no address can be revealed the units
refuse to go on (`Step.retOutRefused`, `State.refused`), a fault, not
undefined behaviour. An external call's argument view (`Mem.argViewAt`)
resolves such a byte too, except in padding.

The fixtures are `SemTestsLostFrag`'s: `bndDeadU`, where `saved` (block
1) is shared at `0x1010` and holds fragment 0 of a pointer to `local`
(block 2), dead with no address, and `bndDead`, where `local` has the
address `0x1234`.

* `bndU_not_resolved`, `bndU_deadAddr`, `bndU_reveal`, `bndU_reveal_every`,
  `bndU_handover_snap`, `bndU_snap_contrast` (`c17-143`): the handover
  reveals `local`'s address; its only results are `bndDeadU` with
  `local` at an address `Mem.DeadAddr` allows, and there every snapshot
  gives `saved` the low byte of that address, where before the reveal
  any byte was allowed (`SemTestsLostFrag.snap_unplaced_any`);
* `bndU_return_step`, `bndU_return_every`, `bndU_return_not_refused`
  (`c17-143`): the same at a return of `0` from an `int` function;
* `huge_no_reveal`, `huge_return_refused`, `huge_return_only_refused`,
  `huge_return_fault`: with `local` too large for any address, no
  resolution exists, and the return steps only to `State.refused`, a
  fault of the open semantics, not undefined behaviour;
* `argView_pad`: an aggregate argument holding a dead pointer's
  fragments is viewed as the resolved integer byte where the structure
  keeps its bytes, and as the fragment in its padding.
-/

namespace VerifiedCC.C.SemTestsRevealShared

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests (T)
open VerifiedCC.C.SemTestsLostFrag
open VerifiedCC.C.SemTestsStructAbi (cs2 pad_at_padding laidOut_flat)

/-! ### The fixture's blocks -/

theorem bndDeadU_blocks2 : bndDeadU.blocks 2 = some deadU := rfl

/-- The only live block of `bndDeadU` is `saved`, shared. -/
theorem bndDeadU_alive {b : BlockId} {blk : Block} (hb : bndDeadU.blocks b = some blk) (hal : blk.alive = true) :
    b = 1 ∧ blk = savedShared := by
  rcases b with _ | _ | _ | _ | b <;>
    simp [bndDeadU, bndDead, lfDead, innerBlocks, lfCopied, lfMem, lfMem0, Mem.freeAll, Mem.free,
      Mem.update] at hb <;>
    subst hb <;> simp_all

/-- A memory that is `bndDeadU` except at the dead block 2. -/
def LikeU (m : Mem) : Prop :=
  (∀ b, b ≠ 2 → m.blocks b = bndDeadU.blocks b) ∧ ∃ blk, m.blocks 2 = some blk ∧ blk.alive = false

theorem likeU_alive {m : Mem} (hm : LikeU m) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk)
    (hal : blk.alive = true) : b = 1 ∧ blk = savedShared := by
  by_cases h2 : b = 2
  · subst h2; obtain ⟨blk', hb', hal'⟩ := hm.2; rw [hb] at hb'; cases hb'; rw [hal] at hal'; cases hal'
  · rw [hm.1 b h2] at hb; exact bndDeadU_alive hb hal

/-- The only shared address of such a memory is `saved`'s. -/
theorem likeU_sharedAt {m : Mem} (hm : LikeU m) {a b blk base} (h : m.SharedAt a b blk base) :
    b = 1 ∧ blk = savedShared ∧ base = 0x1010 ∧ a = 0x1010 := by
  obtain ⟨hb, hal, -, -, hadr, h1, h2⟩ := h
  obtain ⟨rfl, rfl⟩ := likeU_alive hm hb hal
  simp only [savedShared, Option.some.injEq] at hadr; subst hadr
  simp [savedShared, objN] at h2
  exact ⟨rfl, rfl, rfl, by omega⟩

theorem likeU_saved {m : Mem} (hm : LikeU m) : m.blocks 1 = some savedShared := hm.1 1 (by decide)

theorem likeU_savedAt {m : Mem} (hm : LikeU m) : m.SharedAt 0x1010 1 savedShared 0x1010 :=
  ⟨likeU_saved hm, rfl, rfl, rfl, rfl, by decide, by decide⟩

/-- The only shared fragment of such a memory is `saved`'s, of `&local`. -/
theorem likeU_sharedFrag {m : Mem} (hm : LikeU m) {p : Ptr} (h : m.SharedFrag p) : p = .blk 2 0 .whole := by
  obtain ⟨a, b, blk, base, i, hs, hc⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := likeU_sharedAt hm hs
  simp [savedShared, objN] at hc
  exact hc.1.symm

theorem likeU_sharedFrag_mk {m : Mem} (hm : LikeU m) : m.SharedFrag (.blk 2 0 .whole) :=
  ⟨0x1010, 1, savedShared, 0x1010, 0, likeU_savedAt hm, rfl⟩

/-- Such a memory with `local` unplaced is not resolved. -/
theorem likeU_not_resolved {m : Mem} (hm : LikeU m) {blk : Block} (hb : m.blocks 2 = some blk)
    (hna : blk.addr = none) : ¬ m.SharedResolved := fun h => by
  obtain ⟨blk', hb', hal⟩ := hm.2
  rw [hb] at hb'; cases hb'
  have := h _ (likeU_sharedFrag_mk hm) 2 0 .whole blk rfl hb hal
  rw [hna] at this; cases this

/-- Such a memory with `local` placed is resolved. -/
theorem likeU_resolved {m : Mem} (hm : LikeU m) (h : ∀ blk, m.blocks 2 = some blk → blk.addr.isSome = true) :
    m.SharedResolved := by
  intro p hp b off _ blk hn hb _
  obtain rfl := likeU_sharedFrag hm hp
  cases hn
  exact h blk hb

/-- At a return of an integer from such a memory, the sharing closure
changes nothing: everything alive is shared already. -/
theorem likeU_expose_done {m : Mem} (hm : LikeU m) (z : Int) : m.ExposeClosure [.int z] m :=
  .done fun _ blk hr hb => by
    obtain ⟨blk', hb', hal⟩ := hr.1
    rw [hb] at hb'; cases hb'
    obtain ⟨rfl, rfl⟩ := likeU_alive hm hb hal
    rfl

theorem likeU_expose_eq {m m₃ : Mem} (hm : LikeU m) {z : Int} (h : m.ExposeClosure [.int z] m₃) : m₃ = m := by
  cases h with
  | done => rfl
  | step hs _ =>
    cases hs with
    | mk hr hb hsh _ =>
      obtain ⟨blk', hb', hal⟩ := hr.1
      rw [hb] at hb'; cases hb'
      obtain ⟨rfl, rfl⟩ := likeU_alive hm hb hal
      cases hsh

theorem likeU_bndDeadU : LikeU bndDeadU := ⟨fun _ _ => rfl, deadU, rfl, rfl⟩

theorem update_blocks_self {m : Mem} {b : BlockId} {blk : Block} : (m.update b blk).blocks b = some blk := by
  simp [Mem.update]

/-- `bndDeadU` with `local` placed at `a`, as a reveal leaves it. -/
def bndPlaced (a : Nat) : Mem := bndDeadU.update 2 { deadU with addr := some a }

theorem bndPlaced_blocks2 (a : Nat) : (bndPlaced a).blocks 2 = some { deadU with addr := some a } := by
  simp [bndPlaced, Mem.update]

theorem likeU_bndPlaced (a : Nat) : LikeU (bndPlaced a) :=
  ⟨fun b hb => by simp [bndPlaced, Mem.update, hb], _, bndPlaced_blocks2 a, rfl⟩

theorem bndPlaced_resolved (a : Nat) : (bndPlaced a).SharedResolved :=
  likeU_resolved (likeU_bndPlaced a) fun blk hb => by rw [bndPlaced_blocks2] at hb; cases hb; rfl

theorem bndPlaced_intByte (a : Nat) :
    (bndPlaced a).intByte (.frag (.blk 2 0 .whole) 0) = some ((bytesOfInt 8 a).getD 0 0) := by
  simp [Mem.intByte, Mem.norm, Mem.fragAddr, bndPlaced_blocks2]

/-! ### The handover reveals the dead pointee (`c17-143`) -/

/-- **Before the handover, `saved`'s byte is unresolved**: `local` died
with no address, so `bndDeadU` is not `Mem.SharedResolved`. -/
theorem bndU_not_resolved : ¬ bndDeadU.SharedResolved :=
  likeU_not_resolved likeU_bndDeadU bndDeadU_blocks2 rfl

/-- `lfPl` places `bndDeadU`, `local` at `0x1234`. -/
theorem bndU_consistent : Mem.Consistent bndDeadU lfPl ∧ Mem.Bounded bndDeadU lfPl := by
  refine ⟨⟨?_, ?_, by simp [bndDeadU, bndDead, lfDead, innerBlocks, lfCopied, lfMem, lfMem0, Mem.freeAll,
    Mem.free, Mem.update]⟩, ?_⟩
  · intro b blk h
    rcases b with _ | _ | _ | _ | b <;>
      simp [bndDeadU, bndDead, lfDead, innerBlocks, lfCopied, lfMem, lfMem0, Mem.freeAll, Mem.free,
        Mem.update, lfPl, pBlk, savedShared, localBlk, localBlk0, qBlk, objN] at h ⊢ <;>
      subst h <;> simp [Block.Fits, Mem.addrBound]
  · intro b b' blk blk' hne h h' _ _
    rcases b with _ | _ | _ | _ | b <;> rcases b' with _ | _ | _ | _ | b' <;>
      simp [bndDeadU, bndDead, lfDead, innerBlocks, lfCopied, lfMem, lfMem0, Mem.freeAll, Mem.free,
        Mem.update, lfPl, pBlk, savedShared, localBlk, localBlk0, qBlk, objN] at h h' hne ⊢ <;>
      subst h <;> subst h' <;> simp
  · intro b blk h
    rcases b with _ | _ | _ | _ | b <;>
      simp [bndDeadU, bndDead, lfDead, innerBlocks, lfCopied, lfMem, lfMem0, Mem.freeAll, Mem.free,
        Mem.update, lfPl, pBlk, savedShared, localBlk, localBlk0, qBlk, objN] at h ⊢ <;>
      subst h <;> simp [Mem.addrBound]

theorem bndU_deadAddr : Mem.DeadAddr bndDeadU 2 deadU 0x1234 :=
  ⟨by decide, by decide, by simp [deadU, localBlkU, objN, Mem.addrBound],
    lfPl, Mem.placement_of_bounded bndU_consistent.1 bndU_consistent.2, rfl⟩

/-- **The handover can reveal `local`** (`c17-143`): `bndDeadU`
resolves to `bndDeadU` with `local` at `0x1234`. -/
theorem bndU_reveal : bndDeadU.RevealShared (bndPlaced 0x1234) :=
  .step (likeU_sharedFrag_mk likeU_bndDeadU) (.fresh bndDeadU_blocks2 rfl rfl bndU_deadAddr)
    (.done (bndPlaced_resolved _))

/-- The resolutions of a memory like `bndDeadU` whose `local` has no
address: each records an address that `Mem.DeadAddr` allows. -/
theorem likeU_reveal_every {m m₄ : Mem} (hm : LikeU m) {blk : Block} (hb : m.blocks 2 = some blk)
    (hna : blk.addr = none) (h : m.RevealShared m₄) :
    ∃ a, m.DeadAddr 2 blk a ∧ m₄ = m.update 2 { blk with addr := some a } := by
  cases h with
  | done hr => exact absurd hr (likeU_not_resolved hm hb hna)
  | step hf hd hr =>
    obtain rfl := likeU_sharedFrag hm hf
    change Mem.RevealDead m (.blk 2 0 .whole) _ at hd
    cases hd with
    | known hb' _ ha => rw [hb] at hb'; cases hb'; rw [hna] at ha; cases ha
    | none hb' => rw [hb] at hb'; cases hb'
    | other hne => exact absurd rfl (hne _ _ _)
    | fresh hb' _ _ hv =>
      rw [hb] at hb'; cases hb'
      refine ⟨_, hv, ?_⟩
      refine hr.eq_of_resolved (likeU_resolved ⟨fun b hb2 => ?_, _, update_blocks_self, ?_⟩ fun blk' h' => ?_)
      · simp [Mem.update, hb2, hm.1 b hb2]
      · obtain ⟨blk', hb'', hal⟩ := hm.2; rw [hb] at hb''; cases hb''; exact hal
      · simp [Mem.update] at h'; subst h'; rfl

/-- **Every resolution of `bndDeadU`** (`c17-143`) is `bndDeadU` with
`local` at an address `Mem.DeadAddr` allows. -/
theorem bndU_reveal_every (m₄ : Mem) (h : bndDeadU.RevealShared m₄) :
    ∃ a, bndDeadU.DeadAddr 2 deadU a ∧ m₄ = bndPlaced a :=
  likeU_reveal_every likeU_bndDeadU bndDeadU_blocks2 rfl h

/-- Every snapshot of `bndDeadU` with `local` at `a` gives `saved` the
low byte of `a`. -/
theorem bndPlaced_snap (a : Nat) (s : Nat → Option (BitVec 8)) (h : (bndPlaced a).SnapOK s) :
    s 0x1010 = some ((bytesOfInt 8 a).getD 0 0) := by
  obtain ⟨v, hv, hw⟩ := h _ _ _ _ (likeU_savedAt (likeU_bndPlaced a))
  rw [hv, hw _ (bndPlaced_intByte a)]

/-- A snapshot of `bndDeadU` with `local` at `0x1234`. -/
def snap34 : Nat → Option (BitVec 8) := fun x => if x = 0x1010 then some 0x34 else none

theorem bndPlaced_snap34 : (bndPlaced 0x1234).SnapOK snap34 := by
  intro a b blk base hs
  obtain ⟨rfl, rfl, rfl, rfl⟩ := likeU_sharedAt (likeU_bndPlaced _) hs
  refine ⟨0x34, rfl, fun w hw => ?_⟩
  have : (bndPlaced 0x1234).intByte (savedShared.contents (0x1010 - 0x1010)) = some 0x34 := by
    rw [show savedShared.contents (0x1010 - 0x1010) = .frag (.blk 2 0 .whole) 0 from rfl, bndPlaced_intByte]
    decide
  rw [this] at hw; cases hw; rfl

/-- **The handover fixes `saved`'s byte** (`c17-143`): after the
resolution, every snapshot gives `saved` the low byte of the address
revealed for `local`, an address `Mem.DeadAddr` allows. -/
theorem bndU_handover_snap (m₄ : Mem) (s : Nat → Option (BitVec 8)) (hr : bndDeadU.RevealShared m₄)
    (hs : m₄.SnapOK s) : ∃ a, bndDeadU.DeadAddr 2 deadU a ∧ m₄ = bndPlaced a ∧
      s 0x1010 = some ((bytesOfInt 8 a).getD 0 0) := by
  obtain ⟨a, ha, rfl⟩ := bndU_reveal_every m₄ hr
  exact ⟨a, ha, rfl, bndPlaced_snap a s hs⟩

/-- **The contrast** (`c17-143`): the raw snapshot predicate on
`bndDeadU` lets `saved` be `0` or `1`
(`SemTestsLostFrag.snap_unplaced_any`), but once the handover has
resolved it, any two snapshots of the result agree on `saved`. -/
theorem bndU_snap_contrast :
    (bndDeadU.SnapOK (fun a => if a = 0x1010 then some 0 else none) ∧
      bndDeadU.SnapOK (fun a => if a = 0x1010 then some 1 else none)) ∧
    ∀ m₄ s s', bndDeadU.RevealShared m₄ → m₄.SnapOK s → m₄.SnapOK s' → s 0x1010 = s' 0x1010 := by
  refine ⟨⟨snap_unplaced_any 0, snap_unplaced_any 1⟩, fun m₄ s s' hr hs hs' => ?_⟩
  obtain ⟨a, -, rfl⟩ := bndU_reveal_every m₄ hr
  rw [bndPlaced_snap a s hs, bndPlaced_snap a s' hs']

/-! ### The same at a return (`c17-143`) -/

/-- A return of an integer from a memory like `bndDeadU` converts it
without changing memory. -/
theorem toAbiRet_int_mem {L : Linked} {cs es} {m m₁ : Mem} {t z r}
    (h : ToAbiRet L cs es m t (.int z) m₁ r) : m₁ = m := by
  cases h with
  | void => rfl
  | val ha => exact VerifiedCC.C.SemTestsSnap.toAbi_int_same ha ⟨_, rfl⟩

theorem toAbiRet_int0 {L : Linked} {a : Act} {m : Mem} (hT : L.target = T)
    (hty : a.fn.type.ret.ty.nonAtomic = .int .int) :
    ToAbiRet L (L.comps a.unit) (L.enums a.unit) m a.fn.type.ret.ty.nonAtomic (.int 0) m
      (some (.mk 32 (BitVec.ofInt 32 0))) := by
  rw [hty]; exact .val (.int (by rw [hT]; rfl : scalarSize L.target (.int .int) = some 4))

/-- **A return of `0` from `bndDeadU` steps** (`c17-143`), to the
environment, with `local` revealed at `0x1234` and the snapshot giving
`saved` `0x34`. -/
theorem bndU_return_step (L : Linked) (E : EnvSpec) (log : List Event) (a : Act) (hT : L.target = T)
    (hty : a.fn.type.ret.ty.nonAtomic = .int .int) (hd : a.resDest = none) :
    Step L E log (.ret (.int 0) .stop a [] bndDeadU) (some (.retOut (some (.mk 32 (BitVec.ofInt 32 0))) snap34))
      (.wait [] (bndPlaced 0x1234).recordRet) :=
  .retOut (fun _ _ _ _ _ h => by cases h) hd (toAbiRet_int0 hT hty) (likeU_expose_done likeU_bndDeadU 0)
    bndU_reveal bndPlaced_snap34

/-- **Every return of `0` from `bndDeadU` reveals `local`**
(`c17-143`): it continues from `bndDeadU` with `local` at an address
`Mem.DeadAddr` allows, and its snapshot gives `saved` the low byte of
that address. -/
theorem bndU_return_every (L : Linked) (E : EnvSpec) (log : List Event) (a : Act) (r : Option AbiVal)
    (sn : Snapshot) (s' : State) (h : Step L E log (.ret (.int 0) .stop a [] bndDeadU) (some (.retOut r sn)) s') :
    ∃ a', bndDeadU.DeadAddr 2 deadU a' ∧ sn 0x1010 = some ((bytesOfInt 8 a').getD 0 0) ∧
      s' = .wait [] (bndPlaced a').recordRet := by
  cases h with
  | retOut _ _ hr hc hrs hsn =>
    obtain rfl := toAbiRet_int_mem hr
    obtain rfl := likeU_expose_eq likeU_bndDeadU hc
    obtain ⟨a', ha', rfl, hs⟩ := bndU_handover_snap _ _ hrs hsn
    exact ⟨a', ha', hs, rfl⟩
  | retOutMem _ _ hv => cases hv

/-- **A return of `0` from `bndDeadU` is never refused**: a resolution
exists. -/
theorem bndU_return_not_refused (L : Linked) (E : EnvSpec) (log : List Event) (a : Act) :
    ¬ Step L E log (.ret (.int 0) .stop a [] bndDeadU) none .refused := by
  intro h
  cases h with
  | retOutRefused _ _ hr hc hn =>
    obtain rfl := toAbiRet_int_mem hr
    obtain rfl := likeU_expose_eq likeU_bndDeadU hc
    exact hn ⟨_, bndU_reveal⟩
  | retOutMemRefused _ _ hv => cases hv

/-! ### The refusal -/

/-- `local`, dead with no address, as large as the address space. -/
def hugeU : Block := { deadU with size := Mem.addrBound }

/-- `bndDeadU` with `local` too large for any address. -/
def bndHuge : Mem := bndDeadU.update 2 hugeU

theorem bndHuge_blocks2 : bndHuge.blocks 2 = some hugeU := by simp [bndHuge, Mem.update]

theorem likeU_bndHuge : LikeU bndHuge :=
  ⟨fun b hb => by simp [bndHuge, Mem.update, hb], _, bndHuge_blocks2, rfl⟩

/-- **No resolution of `bndHuge` exists**: no positive address fits
`local` (`Mem.DeadAddr`). -/
theorem huge_no_reveal : ¬ ∃ m', bndHuge.RevealShared m' := by
  rintro ⟨m', h⟩
  obtain ⟨a, ⟨-, hpos, hle, -⟩, -⟩ := likeU_reveal_every likeU_bndHuge bndHuge_blocks2 rfl h
  simp [hugeU] at hle
  omega

/-- **A return of `0` from `bndHuge` is refused**, by
`Step.retOutRefused`. -/
theorem huge_return_refused (L : Linked) (E : EnvSpec) (log : List Event) (a : Act) (hT : L.target = T)
    (hty : a.fn.type.ret.ty.nonAtomic = .int .int) (hd : a.resDest = none) :
    Step L E log (.ret (.int 0) .stop a [] bndHuge) none .refused :=
  .retOutRefused (fun _ _ _ _ _ h => by cases h) hd (toAbiRet_int0 hT hty) (likeU_expose_done likeU_bndHuge 0)
    huge_no_reveal

/-- **The refusal is the return's only step**: from `bndHuge`, a return
of `0` from an `int` function that is not `_Noreturn` steps silently to
`State.refused` and nowhere else. -/
theorem huge_return_only_refused (L : Linked) (E : EnvSpec) (log : List Event) (a : Act) (hT : L.target = T)
    (hty : a.fn.type.ret.ty.nonAtomic = .int .int) (hd : a.resDest = none) (hnr : ¬ L.NoreturnFn a.fn)
    (l : Option Event) (s' : State)
    (h : Step L E log (.ret (.int 0) .stop a [] bndHuge) l s') : l = none ∧ s' = .refused := by
  have hv := toAbiRet_int0 (m := bndHuge) hT hty
  cases h with
  | retOut _ _ hr hc hrs _ =>
    obtain rfl := toAbiRet_int_mem hr
    obtain rfl := likeU_expose_eq likeU_bndHuge hc
    exact absurd ⟨_, hrs⟩ huge_no_reveal
  | retOutRefused => exact ⟨rfl, rfl⟩
  | retOutUB _ _ _ _ h => exact absurd ⟨_, _, hv⟩ h
  | retOutShareUB _ _ _ _ h => exact absurd ⟨_, _, _, hv, likeU_expose_done likeU_bndHuge 0⟩ h
  | retNoreturnUB h => exact absurd h hnr
  | retOutMem _ h | retOutMemShareUB _ h | retOutMemGone _ h | retOutMemRefused _ h => exact nomatch hd.symm.trans h

/-- **The refusal is a fault, not undefined behaviour**: in the open
semantics, the return from `bndHuge` has a step, and each of its steps
ends in a state that is a fault and not undefined behaviour. -/
theorem huge_return_fault (L : Linked) (E : EnvSpec) (log : List Event) (a : Act) (hT : L.target = T)
    (hty : a.fn.type.ret.ty.nonAtomic = .int .int) (hd : a.resDest = none) (hnr : ¬ L.NoreturnFn a.fn) :
    (∃ l c', (openLTS L E).step (.ret (.int 0) .stop a [] bndHuge, log) l c') ∧
      ∀ l c', (openLTS L E).step (.ret (.int 0) .stop a [] bndHuge, log) l c' →
        (openLTS L E).fault c' ∧ ¬ (openLTS L E).ub c' := by
  refine ⟨⟨none, (.refused, log), huge_return_refused L E log a hT hty hd, by simp⟩, fun l c' ⟨hs, _⟩ => ?_⟩
  obtain ⟨-, he⟩ := huge_return_only_refused L E log a hT hty hd hnr l c'.1 hs
  obtain ⟨s, lg⟩ := c'
  simp only at he; subst he
  exact ⟨trivial, id⟩

/-! ### The argument view keeps padding unresolved -/

/-- An argument of type `struct pt { char c; int x; long y; }`
(`SemTestsStructAbi.cs2`, entry 0; bytes 1 to 3 are padding) holding
fragment 1 of `&local` in padding byte 1 and fragment 0 in `x`'s byte 4. -/
def ptBs : List AByte :=
  [.int 7, .frag (.blk 2 0 .whole) 1, .undef, .undef, .frag (.blk 2 0 .whole) 0, .int 0, .int 0, .int 0] ++
    List.replicate 8 (.int 0)

theorem bndDead_intByte0 : bndDead.intByte (.frag (.blk 2 0 .whole) 0) = some 0x34 := by decide +kernel

theorem bndDead_intByte1 : bndDead.intByte (.frag (.blk 2 0 .whole) 1) = some 0x12 := by decide +kernel

/-- **An external call's view of an aggregate argument resolves only
the bytes the structure keeps** (`c17-143`; C17 6.2.6.1p6): with
`local` dead at `0x1234` (`bndDead`), the argument `ptBs` of type
`struct pt` is viewed (`Mem.argViewAt`) with byte 4, of `x`, as the
integer `0x34`, and with byte 1, padding, as `Mem.byteView`'s fragment,
though it too resolves (`Mem.byteViewRes` gives `0x12`). -/
theorem argView_pad :
    ∃ vs, Mem.argViewAt T cs2 bndDead (.composite 0) (.agg ptBs) = .agg vs ∧
      vs[4]? = some (.int 0x34) ∧ vs[1]? = some (.frag (bndDead.ptrView (.blk 2 0 .whole)) 1) ∧
      bndDead.byteViewRes (.frag (.blk 2 0 .whole) 1) = .int 0x12 := by
  have hl : LaidOut T cs2 (.composite 0) := laidOut_flat rfl rfl
  have hres : ∀ i, bndDead.byteViewRes (.frag (.blk 2 0 .whole) i) =
      match bndDead.intByte (.frag (.blk 2 0 .whole) i) with
      | some v => .int v
      | none => .frag (bndDead.ptrView (.blk 2 0 .whole)) i := by
    intro i
    simp only [Mem.byteViewRes, Mem.norm]
    cases bndDead.intByte (.frag (.blk 2 0 .whole) i) <;> rfl
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · simp [ptBs, hl, pad_at_padding.2]
    rw [hres, bndDead_intByte0]
    rfl
  · simp [ptBs, pad_at_padding.1]
    rfl
  · rw [hres, bndDead_intByte1]

end VerifiedCC.C.SemTestsRevealShared
