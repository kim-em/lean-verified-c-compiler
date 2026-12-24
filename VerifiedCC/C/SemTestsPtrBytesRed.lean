/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsPtrBytes
import VerifiedCC.C.SemTestsMultidim

/-!
# Comparisons and subtractions of reconstructed ambiguous pointers (#440)

The expression steps that consume `Mem.SameObj` (`Red.ptrRel`,
`Red.ptrDiff`), and the uses after a link, on the fixtures of
`VerifiedCC.C.SemTestsPtrBytes`, with `int *` operands. The module holds
reduction witnesses, results quantified over every reduction where it
says *every*, and separate assertions about the memory operations
(`Mem.link`, `Mem.commit`, `Mem.free`) that the steps thread
(`link_merges_class`, `free_keeps_class`, for instance).

* At the boundary of `y` (block 2) and `x` (block 0), two distinct
  ambiguities with the same candidates (`qm true 2 c`, identifiers 0 and
  1): `<` is 0 and `<=` is 1, `-` is 0, each linking them, in every step
  on operand values with empty footprints (`boundary_rel`,
  `boundary_diff`), and `<` 0 and `<=` 1 have a step with a synthetic read
  of `p`'s slot in each operand's footprint (`boundary_rel_reads`, one
  positive witness each); `==` is 1 in every step and links
  nothing (`boundary_eq_no_link`); with the operands' evaluations writing
  and reading `p`'s slot unsequenced, neither `<` nor `-` has a step
  (`boundary_conflict_none`, 6.5p2).
* After the link, a load through the second (not its class's
  representative) picks `x` for both, so the first minus one element has
  no step (`link_load_then_sub`); a subtraction from the second picks
  `y` for both, so a load through the first has no step
  (`link_sub_then_load`). Linking a class of two redirects both, and a
  choice recorded through identifier 2 is read through 0 and 1
  (`link_merges_class`).
* With `z` (block 3) just above `x`, the start of `x` and one past it,
  each standing for a reconstructed ambiguity linked to a second
  identifier (`tmL`, a synthetic state with seeded identifiers): in that order their difference is `-1` element and
  `<` is 1, in the other `1` and 0, and every step commits both classes to
  `x`, after which all four pointers normalise into `x` (`shared_diff`,
  `shared_diff_every`, `shared_rel`, `shared_sameObj_every`); the
  malformed stride 3 has no step (`shared_diff_nondivisible`), nor has
  stride 0 on the boundary pair, which `SameObj` would link at offsets 0
  and 0 (`shared_diff_zero_scale`).
* Threaded commitments: with the class of one past `x` committed to `x`,
  the comparison through an alias commits the other to `x` too
  (`alias_shared_choice`); committed to `z`, it has no step in either
  order (`alias_other_choice`); ambiguities with no common candidate are
  never related (`sameObj_disjoint_none`), and have no step of `<` or `-`
  (`rel_disjoint_none`), nor has an operand with empty provenance, null
  included, in either order (`rel_addr_none`); ambiguities sharing one
  candidate, either already committed, are not related by the crossed
  rules (`sameObj_crossed_committed_none`).
* The environment's returns (`OfAbi.ptr`): two returns of `&x`'s address
  are distinct ambiguities, related by a link; a third, after the class
  is committed to `x` (by a direct `Mem.commit`, standing for a use: how
  uses commit is `link_load_then_sub`, `link_sub_then_load`), is a fresh
  one, its own representative with no choice, while the first two still
  normalise to `&x`, and a commit of it to `y` leaves them there
  (`abi_returns`). The environment's free of `x` after the link keeps the
  class and its choice (`free_keeps_class`): unchosen, both normalise to one past `y` and compare there
  (`free_upper`); committed to `x`, they have no step right after the
  free (`free_other_branches`, `free_keeps_class`), nor with a block inserted at `x`'s old
  address (`free_upper`, a synthetic `Mem.update`, not an allocation);
  with `y` freed instead they compare at `&x`, and with both freed they
  have no step (`free_other_branches`).
-/

namespace VerifiedCC.C.SemTestsPtrBytesRed

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsMultidim VerifiedCC.C.SemTestsPtrBytes

/-- `int *`. -/
def intPtrQT : QualType := .mk (.pointer intTy) {} none

/-- An `int *` operand (its value is supplied evaluated). -/
def pE : Ast.Expr := .mk (.var (.local "p")) intPtrQT .rvalue default

/-- `p op q` for two `int *` operands, already evaluated, with the
footprints `f₁` and `f₂` of their evaluations. -/
def cmpR (o : CmpOp) (p q : Ptr) (f₁ f₂ : List Touch := []) : RExpr :=
  .op (.cmp o .pointer pE pE false) intTy [.val (.ptr p) f₁, .val (.ptr q) f₂]

/-- `p - q` for two `int *` operands: in elements of 4 bytes, of type
`long` (6.5.6p9). -/
def subR (p q : Ptr) (f₁ f₂ : List Touch := []) : RExpr :=
  .op (.ptrDiff pE pE 4) longTy [.val (.ptr p) f₁, .val (.ptr q) f₂]

/-- A deliberately malformed subtraction node, with the element size `sz`
the frontend never gives an `int *` (3 or 0): the guards of `Red.ptrDiff`
on the stride. -/
def subStrideR (sz : Nat) (p q : Ptr) : RExpr :=
  .op (.ptrDiff pE pE sz) longTy [.val (.ptr p) [], .val (.ptr q) []]

/-- `p - n` for an `int *` `p`: an `int *` (6.5.6p8). -/
def decR (p : Ptr) (n : Int) : RExpr :=
  .op (.ptrAdd pE (ex (.intConst 1)) 4 true) intPtrQT [.val (.ptr p) [], .val (.int n) []]

/-- The boundary memory with the identifier counter at 2: after two loads
of `p` at the boundary when each issues an ambiguity (`boundary_two_loads`
gives the two loads under the byte premises its caller supplies, and
`boundary_two_loads_ints`, `boundary_two_loads_stored` instantiate them; with the intact fragments of a stored ambiguity,
`ambFrags`, a load keeps that ambiguity and the counter instead,
`whole_amb_control`, and with `pFrags`, the fragments of `&x`, it gives
`&x`). -/
abbrev M2 (c : Nat → AByte) : Mem := qm true 2 c

theorem x_live (m : Mem) (h : m.blocks 0 = some (xBlk true)) : m.isLiveObject 0 := ⟨_, h, rfl, rfl⟩

/-! ### The boundary pair -/

/-- **`<` and `<=` on the two boundary ambiguities**: 0 and 1, and the
memory links them; **every** step of each is that one. -/
theorem boundary_rel (c : Nat → AByte) :
    Red ctxA (cmpR .lt (.amb 2 0 0 .whole) (.amb 2 0 1 .whole)) (M2 c) (.val (.int 0) []) ((M2 c).link 0 1) ∧
      Red ctxA (cmpR .le (.amb 2 0 0 .whole) (.amb 2 0 1 .whole)) (M2 c) (.val (.int 1) []) ((M2 c).link 0 1) ∧
      (∀ r' m', Red ctxA (cmpR .lt (.amb 2 0 0 .whole) (.amb 2 0 1 .whole)) (M2 c) r' m' →
        r' = .val (.int 0) [] ∧ m' = (M2 c).link 0 1) ∧
      ∀ r' m', Red ctxA (cmpR .le (.amb 2 0 0 .whole) (.amb 2 0 1 .whole)) (M2 c) r' m' →
        r' = .val (.int 1) [] ∧ m' = (M2 c).link 0 1 := by
  have hs := (sameObj_distinct_amb (M2 c) 2 0 0 1 (by decide) rfl rfl (x_live _ rfl)).1
  refine ⟨.ptrRel (o₁ := 0) (o₂ := 0) (Or.inl rfl) noConflict_nil2 hs,
    .ptrRel (o₁ := 0) (o₂ := 0) (Or.inr (Or.inr (Or.inl rfl))) noConflict_nil2 hs, fun r' m' h => ?_,
    fun r' m' h => ?_⟩ <;>
  cases h with
  | vmStride hk => simp_all [vmStride]
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | ptrEq ho => simp at ho
  | cmpFlt hf => simp [cmpFltOf] at hf
  | cmpCplx ho => simp at ho
  | cmpNullptr ho => simp at ho
  | ptrRel _ _ hs' =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := (sameObj_distinct_amb (M2 c) 2 0 0 1 (by decide) rfl rfl (x_live _ rfl)).2 _ _ _ _ hs'
    exact ⟨rfl, rfl⟩

theorem boundary_diff (c : Nat → AByte) :
    Red ctxA (subR (.amb 2 0 0 .whole) (.amb 2 0 1 .whole)) (M2 c) (.val (.int 0) []) ((M2 c).link 0 1) ∧
      ∀ r' m', Red ctxA (subR (.amb 2 0 0 .whole) (.amb 2 0 1 .whole)) (M2 c) r' m' →
        r' = .val (.int 0) [] ∧ m' = (M2 c).link 0 1 := by
  have h := sameObj_distinct_amb (M2 c) 2 0 0 1 (by decide) rfl rfl (x_live _ rfl)
  refine ⟨.ptrDiff (k := .long) (sz := 4) (o₁ := 0) (o₂ := 0) noConflict_nil2 h.1 (by decide) (by decide) rfl
    (by decide), fun r' m' hr => ?_⟩
  cases hr with
  | vmStride hk => simp_all [vmStride]
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | ptrDiff _ hs =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h.2 _ _ _ _ hs
    exact ⟨rfl, rfl⟩

/-- **The equality control**: **every** step of `==` on the same two
values is 1, and keeps both identifiers apart (no link, no choice).
`Mem.PtrEq` compares the two by address, which does not tell the
candidates apart; under either common interpretation the two are equal
(6.5.9p6). -/
theorem boundary_eq_no_link (c : Nat → AByte) :
    (∃ m', Red ctxA (cmpR .eq (.amb 2 0 0 .whole) (.amb 2 0 1 .whole)) (M2 c) (.val (.int 1) []) m') ∧
      ∀ r' m', Red ctxA (cmpR .eq (.amb 2 0 0 .whole) (.amb 2 0 1 .whole)) (M2 c) r' m' →
        r' = .val (.int 1) [] ∧ m'.ambRep = id ∧ m'.choiceOf 0 = none ∧ m'.choiceOf 1 = none := by
  have h0 : (M2 c).norm (.amb 2 0 0 .whole) = .amb 2 0 0 .whole := rfl
  have h1 : (M2 c).norm (.amb 2 0 1 .whole) = .amb 2 0 1 .whole := rfl
  refine ⟨⟨_, Red.ptrEq (X := ctxA) (o := .eq) (a := pE) (b := pE) (fe := false) (ty := intTy)
      (p := .amb 2 0 0 .whole) (q := .amb 2 0 1 .whole) (f₁ := []) (f₂ := []) (m := M2 c) (r := true) (Or.inl rfl) noConflict_nil2
      (show (M2 c).PtrEq (.amb 2 0 0 .whole) (.amb 2 0 1 .whole) (0x1000 == 0x1000) from
        .known ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by simp) rfl rfl)⟩, fun r' m' hr => ?_⟩
  cases hr with
  | vmStride hk => simp_all [vmStride]
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | cmpFlt hf => simp [cmpFltOf] at hf
  | cmpCplx _ hf => simp [cmpCplxOf] at hf
  | cmpNullptr _ ha => cases ha
  | ptrRel ho => simp at ho
  | ptrEq _ _ he =>
    rw [h0, h1] at he
    cases he with
    | known _ _ _ ha hb =>
      simp [Mem.ptrAddr, M2, qm, xBlk] at ha hb; subst ha; subst hb
      exact ⟨rfl, rfl, rfl, rfl⟩
    | unknownNe _ _ _ hn => simp [Mem.ptrAddr, M2, qm, xBlk] at hn
    | unknownMay _ _ _ hn => simp [Mem.ptrAddr, M2, qm, xBlk] at hn

/-- A write of `p`'s slot (block 1) and a read of it, unsequenced. -/
def wP : Touch := { write := true, blk := 1, off := 0, size := 8, byCall := false, repr := false, kind := .plain }
def rP : Touch := { wP with write := false }

theorem conflict_wr : ¬ NoConflict [[wP], [rP]] := fun h =>
  h 0 1 _ _ (by decide) rfl rfl ⟨wP, by simp, rP, by simp, by simp [Touch.Same, TouchKind.isOpaque, wP, rP], by simp [wP]⟩

theorem noConflict_rr : NoConflict [[rP], [rP]] := by
  have hf : ∀ (k : Nat) (f : Footprint), ([[rP], [rP]] : List Footprint)[k]? = some f → f = [rP] := by
    rintro (_ | _ | k) f h <;> simp at h <;> exact h.symm
  rintro i j f g - hi hj ⟨x, hx, y, hy, -, hw⟩
  rw [hf i f hi, List.mem_singleton] at hx
  subst hx
  rcases hw with hw | hw
  · simp [rP, wP] at hw
  · have := hf j g hj
    subst this
    rw [List.mem_singleton] at hy
    subst hy
    simp [rP, wP] at hw

/-- **Two reads of the slot are no conflict** (6.5p2): with each operand's
footprint a synthetic read of `p`'s slot (`rP`, one supplied read per
operand; the touch an actual reload appends through `Red.load` can differ,
`repr` for `*slot`, and `slot`'s own read besides), `<` has a step to 0
and `<=` to 1, the footprints kept, and the pair linked. -/
theorem boundary_rel_reads (c : Nat → AByte) :
    Red ctxA (cmpR .lt (.amb 2 0 0 .whole) (.amb 2 0 1 .whole) [rP] [rP]) (M2 c) (.val (.int 0) [rP, rP]) ((M2 c).link 0 1) ∧
      Red ctxA (cmpR .le (.amb 2 0 0 .whole) (.amb 2 0 1 .whole) [rP] [rP]) (M2 c) (.val (.int 1) [rP, rP])
        ((M2 c).link 0 1) := by
  have hs := (sameObj_distinct_amb (M2 c) 2 0 0 1 (by decide) rfl rfl (x_live _ rfl)).1
  exact ⟨.ptrRel (o₁ := 0) (o₂ := 0) (Or.inl rfl) noConflict_rr hs,
    .ptrRel (o₁ := 0) (o₂ := 0) (Or.inr (Or.inr (Or.inl rfl))) noConflict_rr hs⟩

/-- **Unsequenced accesses still make it undefined** (6.5p2): with the
operands' evaluations writing and reading `p`'s slot, unsequenced, the
same pair has no step of `<` or `-`, so nothing is linked. -/
theorem boundary_conflict_none (c : Nat → AByte) (r' : RExpr) (m' : Mem) :
    ¬ Red ctxA (cmpR .lt (.amb 2 0 0 .whole) (.amb 2 0 1 .whole) [wP] [rP]) (M2 c) r' m' ∧
      ¬ Red ctxA (subR (.amb 2 0 0 .whole) (.amb 2 0 1 .whole) [wP] [rP]) (M2 c) r' m' := by
  constructor <;> intro h
  · cases h with
    | vmStride hk => simp_all [vmStride]
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | cmpFlt hf => simp [cmpFltOf] at hf
    | cmpCplx ho => simp at ho
    | cmpNullptr ho => simp at ho
    | ptrEq ho => simp at ho
    | ptrRel _ hnc => exact conflict_wr hnc
  · cases h with
    | vmStride hk => simp_all [vmStride]
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | ptrDiff hnc => exact conflict_wr hnc

/-- The two boundary ambiguities, unlinked, committed apart: a use of the
first picked `x` (a load commits the upper block, `boundary_deref`), and
a use of the second picked `y` (`q - 1` commits the lower,
`link_sub_then_load`). -/
abbrev MO (c : Nat → AByte) : Mem := ((M2 c).commit (.amb 2 0 0 .whole) true).commit (.amb 2 0 1 .whole) false

/-- **Committed apart, they are in different objects**: the first is `&x`,
the second one past `y`; `<` and `-` have no step (6.5.8p5, 6.5.6p9),
while `==` is 1, the two addresses being equal (`Mem.PtrEq.known`; 6.5.9p6
for one past `y` and the start of `x` adjacent to it, with 6.5.9p7 for
the standalone `int` `x` as an array of one element). -/
theorem committed_apart (c : Nat → AByte) (r' : RExpr) (m' : Mem) :
    (MO c).norm (.amb 2 0 0 .whole) = .blk 0 0 .whole ∧ (MO c).norm (.amb 2 0 1 .whole) = .blk 2 16 .whole ∧
      ¬ Red ctxA (cmpR .lt (.amb 2 0 0 .whole) (.amb 2 0 1 .whole)) (MO c) r' m' ∧
      ¬ Red ctxA (subR (.amb 2 0 0 .whole) (.amb 2 0 1 .whole)) (MO c) r' m' ∧
      ∃ m'', Red ctxA (cmpR .eq (.amb 2 0 0 .whole) (.amb 2 0 1 .whole)) (MO c) (.val (.int 1) []) m'' := by
  have h0 : (MO c).norm (.amb 2 0 0 .whole) = .blk 0 0 .whole := by simp [Mem.commit, Mem.choiceOf, Mem.norm, M2, qm]
  have h1 : (MO c).norm (.amb 2 0 1 .whole) = .blk 2 16 .whole := by
    simp [Mem.commit, Mem.choiceOf, Mem.norm, Mem.blockSize, M2, qm, yBlk]
  refine ⟨h0, h1, fun h => ?_, fun h => ?_, ⟨_, Red.ptrEq (X := ctxA) (o := .eq) (a := pE) (b := pE) (fe := false)
      (ty := intTy) (p := .amb 2 0 0 .whole) (q := .amb 2 0 1 .whole) (f₁ := []) (f₂ := []) (m := MO c) (r := true) (Or.inl rfl)
      noConflict_nil2 (by
        rw [h0, h1]
        exact .known (a₁ := 0x1000) (a₂ := 0x1000) ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩
          (by rintro b o₁ o₂ _ _ ⟨h₁, h₂⟩; cases h₁; cases h₂)
          (by simp [Mem.ptrAddr, Mem.commit, Mem.choiceOf, M2, qm, xBlk])
          (by simp [Mem.ptrAddr, Mem.commit, Mem.choiceOf, M2, qm, yBlk]))⟩⟩
  · cases h with
    | vmStride hk => simp_all [vmStride]
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | cmpFlt hf => simp [cmpFltOf] at hf
    | cmpCplx ho => simp at ho
    | cmpNullptr ho => simp at ho
    | ptrEq ho => simp at ho
    | ptrRel _ _ hs => rw [h0, h1] at hs; cases hs
  · cases h with
    | vmStride hk => simp_all [vmStride]
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | ptrDiff _ hs => rw [h0, h1] at hs; cases hs

/-! ### Uses after the link -/

/-- **A load through the second picks `x` for the first**: the load
through `.amb 2 0 1 .whole`, whose representative after `link 0 1` is 0, reads
`x` and records the choice for the class, so the first normalises to
`&x` and the first minus one element has no step (6.5.6p8). -/
theorem link_load_then_sub (c : Nat → AByte) (r' : RExpr) (m'' : Mem) :
    ((M2 c).link 0 1).Load (.int 4 true) 4 (.amb 2 0 1 .whole) 0 0
      (((M2 c).link 0 1).commit (.amb 2 0 1 .whole) true) (.int 0) ∧
      (((M2 c).link 0 1).commit (.amb 2 0 1 .whole) true).norm (.amb 2 0 0 .whole) = .blk 0 0 .whole ∧
      ¬ Red ctxA (decR (.amb 2 0 0 .whole) 1) (((M2 c).link 0 1).commit (.amb 2 0 1 .whole) true) r' m'' := by
  refine ⟨.mk (.amb rfl rfl rfl (by decide) (x_aligned _ true rfl)) rfl
    (.int (ints := [0, 0, 0, 0])
      (.other (fun _ _ h => by cases h) <| .other (fun _ _ h => by cases h) <|
        .other (fun _ _ h => by cases h) <| .other (fun _ _ h => by cases h) .nil) rfl),
    by simp [Mem.link, Mem.commit, Mem.choiceOf, Mem.norm, M2, qm], fun h => ?_⟩
  cases h with
  | vmStride hk => simp_all [vmStride]
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | ptrAdd _ hp =>
    simp [Mem.link, Mem.commit, Mem.choiceOf, Mem.norm, M2, qm] at hp
    cases hp with
    | blk _ _ _ _ h0 => exact absurd h0 (by decide)

/-- **A subtraction from the second picks `y` for the first**: `q - 1`
through `.amb 2 0 1 .whole` is the last element of `y` and records the lower
choice for the class, so the first normalises to one past `y` and a
load through it has no step (6.5.3.2p4). -/
theorem link_sub_then_load (c : Nat → AByte) (b : BlockId) (off : Nat) (m'' : Mem) (v : Val) :
    Red ctxA (decR (.amb 2 0 1 .whole) 1) ((M2 c).link 0 1) (.val (.ptr (.blk 2 12 .whole)) [])
      (((M2 c).link 0 1).commit (.amb 2 0 1 .whole) false) ∧
      (((M2 c).link 0 1).commit (.amb 2 0 1 .whole) false).norm (.amb 2 0 0 .whole) = .blk 2 16 .whole ∧
      ¬ (((M2 c).link 0 1).commit (.amb 2 0 1 .whole) false).Load (.int 4 true) 4 (.amb 2 0 0 .whole) b off m'' v := by
  refine ⟨?_, by simp [Mem.link, Mem.commit, Mem.choiceOf, Mem.norm, Mem.blockSize, M2, qm, yBlk], ?_⟩
  · have := Red.ptrAdd (X := ctxA) (a := pE) (i := ex (.intConst 1)) (sz := 4) (sub := true) (ty := intPtrQT)
      (p := .amb 2 0 1 .whole) (n := 1) (f₁ := []) (f₂ := []) (m := (M2 c).link 0 1) (p' := .blk 2 12 .whole) noConflict_nil2
      (by
        simp only [Mem.link, Mem.choiceOf, Mem.norm, M2, qm]
        exact .ambDown (blk := yBlk) rfl rfl (by decide) (by decide))
    simpa [Mem.commitAdd, decR] using this
  · rintro ⟨hR, -, -⟩
    simp [Mem.link, Mem.commit, Mem.choiceOf, Mem.norm, Mem.blockSize, M2, qm, yBlk] at hR
    cases hR with
    | blk hb _ _ hle => simp at hb; subst hb; exact absurd hle (by decide)

/-- **Linking a class of two redirects both.** With 0 and 2 one class
(representative 0), `link 1 0` puts both in 1's class, and a choice
recorded through 2 is read through 0 and through 1. -/
theorem link_merges_class (m : Mem) (hm : m.ambRep = fun k => if k = 2 then 0 else k)
    (h1 : m.ambChoice 1 = none) :
    (m.link 1 0).ambRep 0 = 1 ∧ (m.link 1 0).ambRep 2 = 1 ∧
      ((m.link 1 0).commit (.amb 2 0 2 .whole) true).choiceOf 0 = some true ∧
      ((m.link 1 0).commit (.amb 2 0 2 .whole) true).choiceOf 1 = some true := by
  simp [Mem.link, Mem.commit, Mem.choiceOf, hm, h1]

/-! ### Two ambiguities sharing one candidate -/

/-- `z`, block 3, `int`, exposed just above `x`. -/
def zBlk : Block := { xBlk true with addr := some 0x1004, born := 3 }

/-- A synthetic state (not reachable as given: `next` is 4 and there is no
block 1): `y`, `x`, `z` adjacent and exposed, with seeded identifiers and
representatives standing for the boundary of `y` and `x` as identifiers
0 and 2 (one class, representative 0), and that of `x` and `z` as 1 and 3
(representative 1); `ch` supplies the recorded choices. For direct
reduction tests. -/
def tmL (ch : Nat → Option Bool) : Mem :=
  { blocks := fun b => if b = 0 then some (xBlk true) else if b = 2 then some yBlk
      else if b = 3 then some zBlk else none,
    next := 4, clock := 4, retMasks := [], handoffViews := [], ambNext := 4, ambChoice := ch, vaSlots := fun _ _ => none,
    ambRep := fun k => if k = 2 then 0 else if k = 3 then 1 else k, vaLive := fun _ _ => false }

/-- **Every** relation of the start of `x` (`.amb 2 0 2 .whole`) and one past it
(`.amb 0 3 3 .whole`), in either order, neither class committed, is in `x` at
offsets 0 and 4, commits both classes to `x`, and then all four pointers
normalise into `x`. -/
theorem shared_sameObj_every (m' : Mem) (bk : BlockId) (o₁ o₂ : Nat) :
    (Mem.SameObj (tmL fun _ => none) (.amb 2 0 2 .whole) (.amb 0 3 3 .whole) m' bk o₁ o₂ →
      bk = 0 ∧ o₁ = 0 ∧ o₂ = 4 ∧ m'.norm (.amb 2 0 0 .whole) = .blk 0 0 .whole ∧ m'.norm (.amb 2 0 2 .whole) = .blk 0 0 .whole ∧
        m'.norm (.amb 0 3 1 .whole) = .blk 0 4 .whole ∧ m'.norm (.amb 0 3 3 .whole) = .blk 0 4 .whole) ∧
    (Mem.SameObj (tmL fun _ => none) (.amb 0 3 3 .whole) (.amb 2 0 2 .whole) m' bk o₁ o₂ →
      bk = 0 ∧ o₁ = 4 ∧ o₂ = 0 ∧ m'.norm (.amb 2 0 0 .whole) = .blk 0 0 .whole ∧ m'.norm (.amb 2 0 2 .whole) = .blk 0 0 .whole ∧
        m'.norm (.amb 0 3 1 .whole) = .blk 0 4 .whole ∧ m'.norm (.amb 0 3 3 .whole) = .blk 0 4 .whole) := by
  constructor <;> intro h <;> cases h <;>
    simp_all [Mem.commit, Mem.choiceOf, Mem.norm, Mem.blockSize, tmL, xBlk]

/-- **The difference of the start of `x` and one past it**, both
reconstructed and linked: `-1` and `1` element. -/
theorem shared_diff :
    Red ctxA (subR (.amb 2 0 2 .whole) (.amb 0 3 3 .whole)) (tmL fun _ => none) (.val (.int (-1)) [])
        (((tmL fun _ => none).commit (.amb 2 0 2 .whole) true).commit (.amb 0 3 3 .whole) false) ∧
      Red ctxA (subR (.amb 0 3 3 .whole) (.amb 2 0 2 .whole)) (tmL fun _ => none) (.val (.int 1) [])
        (((tmL fun _ => none).commit (.amb 0 3 3 .whole) false).commit (.amb 2 0 2 .whole) true) := by
  constructor
  · exact .ptrDiff (k := .long) (o₁ := 0) (o₂ := 4) noConflict_nil2
      (.ambUpLow (by decide) (by simp [Mem.choiceOf, tmL]) rfl (by decide) (x_live _ rfl)) (by decide) (by decide) rfl (by decide)
  · exact .ptrDiff (k := .long) (o₁ := 4) (o₂ := 0) noConflict_nil2
      (.ambLowUp (by decide) rfl rfl (by decide) (x_live _ rfl)) (by decide) (by decide) rfl (by decide)

/-- The four pointers after a relation of the start of `x` and one past
it, both classes committed to `x`. -/
def IntoX (m : Mem) : Prop :=
  m.norm (.amb 2 0 0 .whole) = .blk 0 0 .whole ∧ m.norm (.amb 2 0 2 .whole) = .blk 0 0 .whole ∧
    m.norm (.amb 0 3 1 .whole) = .blk 0 4 .whole ∧ m.norm (.amb 0 3 3 .whole) = .blk 0 4 .whole

/-- **Every** subtraction step of the two, in either order, is `-1` or `1`
element, and commits both classes to `x`. -/
theorem shared_diff_every (r' : RExpr) (m' : Mem) :
    (Red ctxA (subR (.amb 2 0 2 .whole) (.amb 0 3 3 .whole)) (tmL fun _ => none) r' m' → r' = .val (.int (-1)) [] ∧ IntoX m') ∧
      (Red ctxA (subR (.amb 0 3 3 .whole) (.amb 2 0 2 .whole)) (tmL fun _ => none) r' m' → r' = .val (.int 1) [] ∧ IntoX m') := by
  constructor <;> intro h <;> cases h with
  | vmStride hk => simp_all [vmStride]
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | ptrDiff _ hs =>
    first
      | obtain ⟨-, rfl, rfl, h₁, h₂, h₃, h₄⟩ := (shared_sameObj_every _ _ _ _).1 hs
        exact ⟨rfl, h₁, h₂, h₃, h₄⟩
      | obtain ⟨-, rfl, rfl, h₁, h₂, h₃, h₄⟩ := (shared_sameObj_every _ _ _ _).2 hs
        exact ⟨rfl, h₁, h₂, h₃, h₄⟩

/-- **The crossed comparison, both unresolved**: the start of `x` `<` one
past it is 1, and 0 in the other order; every step commits both classes
to `x`. -/
theorem shared_rel (r' : RExpr) (m' : Mem) :
    Red ctxA (cmpR .lt (.amb 2 0 2 .whole) (.amb 0 3 3 .whole)) (tmL fun _ => none) (.val (.int 1) [])
        (((tmL fun _ => none).commit (.amb 2 0 2 .whole) true).commit (.amb 0 3 3 .whole) false) ∧
      Red ctxA (cmpR .lt (.amb 0 3 3 .whole) (.amb 2 0 2 .whole)) (tmL fun _ => none) (.val (.int 0) [])
        (((tmL fun _ => none).commit (.amb 0 3 3 .whole) false).commit (.amb 2 0 2 .whole) true) ∧
      (Red ctxA (cmpR .lt (.amb 2 0 2 .whole) (.amb 0 3 3 .whole)) (tmL fun _ => none) r' m' → r' = .val (.int 1) [] ∧ IntoX m') ∧
      (Red ctxA (cmpR .lt (.amb 0 3 3 .whole) (.amb 2 0 2 .whole)) (tmL fun _ => none) r' m' → r' = .val (.int 0) [] ∧ IntoX m') := by
  refine ⟨.ptrRel (o₁ := 0) (o₂ := 4) (Or.inl rfl) noConflict_nil2
      (.ambUpLow (by decide) (by simp [Mem.choiceOf, tmL]) rfl (by decide) (x_live _ rfl)),
    .ptrRel (o₁ := 4) (o₂ := 0) (Or.inl rfl) noConflict_nil2
      (.ambLowUp (by decide) rfl rfl (by decide) (x_live _ rfl)), fun h => ?_, fun h => ?_⟩ <;>
  cases h with
  | vmStride hk => simp_all [vmStride]
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | cmpFlt hf => simp [cmpFltOf] at hf
  | cmpCplx ho => simp at ho
  | cmpNullptr ho => simp at ho
  | ptrEq ho => simp at ho
  | ptrRel _ _ hs =>
    first
      | obtain ⟨-, rfl, rfl, h₁, h₂, h₃, h₄⟩ := (shared_sameObj_every _ _ _ _).1 hs
        exact ⟨rfl, h₁, h₂, h₃, h₄⟩
      | obtain ⟨-, rfl, rfl, h₁, h₂, h₃, h₄⟩ := (shared_sameObj_every _ _ _ _).2 hs
        exact ⟨rfl, h₁, h₂, h₃, h₄⟩

/-- A byte delta of 4 is no whole number of 3-byte elements: no step. -/
theorem shared_diff_nondivisible (r' : RExpr) (m' : Mem) :
    ¬ Red ctxA (subStrideR 3 (.amb 2 0 2 .whole) (.amb 0 3 3 .whole)) (tmL fun _ => none) r' m' := by
  intro h
  cases h with
  | vmStride hk => simp_all [vmStride]
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | ptrDiff _ hs _ hmod =>
    have := (shared_sameObj_every _ _ _ _).1 hs
    obtain ⟨-, rfl, rfl, -⟩ := this
    exact absurd hmod (by decide)

/-- **An element size of 0 has no step**, even where the rest of the
rule holds: the boundary pair, which `SameObj` would link, is one object
at offsets 0 and 0 (`boundary_diff`), so the distance 0 is a multiple of 0 (`0 % 0 = 0`)
and only `0 < sz` rejects it. -/
theorem shared_diff_zero_scale (c : Nat → AByte) (r' : RExpr) (m' : Mem) :
    ¬ Red ctxA (subStrideR 0 (.amb 2 0 0 .whole) (.amb 2 0 1 .whole)) (M2 c) r' m' := by
  intro h
  cases h with
  | vmStride hk => simp_all [vmStride]
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | ptrDiff _ _ hsz => exact absurd hsz (by decide)

/-! ### Threaded commitments -/

/-- **A shared choice through an alias**: the class of one past `x`
(representative 1) committed to `x`, so its alias `.amb 0 3 3 .whole` normalises
to `x + 1`; the unresolved start of `x` `<` the alias is 1, and the
alias `<` the unresolved start is 0, each committing the start's class to
`x`. -/
theorem alias_shared_choice :
    Red ctxA (cmpR .lt (.amb 2 0 2 .whole) (.amb 0 3 3 .whole)) (tmL fun k => if k = 1 then some false else none)
        (.val (.int 1) []) ((tmL fun k => if k = 1 then some false else none).commit (.amb 2 0 2 .whole) true) ∧
      Red ctxA (cmpR .lt (.amb 0 3 3 .whole) (.amb 2 0 2 .whole)) (tmL fun k => if k = 1 then some false else none)
        (.val (.int 0) []) ((tmL fun k => if k = 1 then some false else none).commit (.amb 2 0 2 .whole) true) := by
  have hn : (tmL fun k => if k = 1 then some false else none).norm (.amb 0 3 3 .whole) = .blk 0 4 .whole := by
    simp [Mem.choiceOf, Mem.norm, Mem.blockSize, tmL, xBlk]
  have hu : (tmL fun k => if k = 1 then some false else none).norm (.amb 2 0 2 .whole) = .amb 2 0 2 .whole := by
    simp [Mem.choiceOf, Mem.norm, Mem.aliveB, tmL, xBlk, yBlk]
  constructor
  · have := Red.ptrRel (X := ctxA) (o := .lt) (a := pE) (b := pE) (fe := false) (ty := intTy)
      (p := .amb 2 0 2 .whole) (q := .amb 0 3 3 .whole) (f₁ := []) (f₂ := [])
      (m := tmL fun k => if k = 1 then some false else none) (Or.inl rfl) noConflict_nil2
      (by rw [hn, hu]; exact .ambSecond (x_live _ rfl))
    exact this
  · have := Red.ptrRel (X := ctxA) (o := .lt) (a := pE) (b := pE) (fe := false) (ty := intTy)
      (p := .amb 0 3 3 .whole) (q := .amb 2 0 2 .whole) (f₁ := []) (f₂ := [])
      (m := tmL fun k => if k = 1 then some false else none) (Or.inl rfl) noConflict_nil2
      (by rw [hn, hu]; exact .secondAmb (x_live _ rfl))
    exact this

/-- **An incompatible choice through an alias**: the class of one past
`x` committed to `z`, so the alias normalises to `&z`; against the start
of `x`, `<` has no step in either order. -/
theorem alias_other_choice (r' : RExpr) (m' : Mem) :
    ¬ Red ctxA (cmpR .lt (.amb 2 0 2 .whole) (.amb 0 3 3 .whole)) (tmL fun k => if k = 1 then some true else none) r' m' ∧
      ¬ Red ctxA (cmpR .lt (.amb 0 3 3 .whole) (.amb 2 0 2 .whole)) (tmL fun k => if k = 1 then some true else none) r' m' := by
  constructor <;> intro h <;> cases h with
  | vmStride hk => simp_all [vmStride]
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | ptrEq ho => simp at ho
  | cmpFlt hf => simp [cmpFltOf] at hf
  | cmpCplx ho => simp at ho
  | cmpNullptr ho => simp at ho
  | ptrRel _ _ hs =>
    simp [Mem.choiceOf, Mem.norm, Mem.aliveB, tmL, xBlk, yBlk] at hs
    cases hs

/-- **No common candidate**: ambiguities between disjoint pairs of blocks
are never related, whatever their identifiers and choices. -/
theorem sameObj_disjoint_none (m m' : Mem) (a b c d i j : Nat) (hc : c ≠ a ∧ c ≠ b) (hd : d ≠ a ∧ d ≠ b)
    (bk : BlockId) (o₁ o₂ : Nat) : ¬ Mem.SameObj m (.amb a b i .whole) (.amb c d j .whole) m' bk o₁ o₂ := by
  intro h; cases h <;> simp_all

/-- **The crossed rules ask both unresolved**: with either of `.amb a b i .whole`
and `.amb b c j .whole` already committed, neither `ambUpLow` nor `ambLowUp`
applies, in either order. -/
theorem sameObj_crossed_committed_none (m m' : Mem) (a b c i j : Nat) (hab : a ≠ b) (hbc : b ≠ c)
    (h : (∃ s, m.choiceOf i = some s) ∨ (∃ s, m.choiceOf j = some s)) (bk : BlockId) (o₁ o₂ : Nat) :
    ¬ Mem.SameObj m (.amb a b i .whole) (.amb b c j .whole) m' bk o₁ o₂ ∧
      ¬ Mem.SameObj m (.amb b c j .whole) (.amb a b i .whole) m' bk o₁ o₂ := by
  rcases h with ⟨s, hs⟩ | ⟨s, hs⟩ <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;> cases h <;> simp_all

/-- **No common candidate, at the consumers**: for any operands that
normalise to ambiguities between disjoint pairs of blocks, `<` and `-`
have no step (no fallback to address order). -/
theorem rel_disjoint_none (m m' : Mem) (p q : Ptr) (a b c d i j : Nat) (hp : m.norm p = .amb a b i .whole)
    (hq : m.norm q = .amb c d j .whole) (hc : c ≠ a ∧ c ≠ b) (hd : d ≠ a ∧ d ≠ b) (r' : RExpr) :
    ¬ Red ctxA (cmpR .lt p q) m r' m' ∧ ¬ Red ctxA (subR p q) m r' m' := by
  constructor <;> intro h
  · cases h with
    | vmStride hk => simp_all [vmStride]
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | cmpFlt hf => simp [cmpFltOf] at hf
    | cmpCplx ho => simp at ho
    | cmpNullptr ho => simp at ho
    | ptrEq ho => simp at ho
    | ptrRel _ _ hs => rw [hp, hq] at hs; exact sameObj_disjoint_none _ _ _ _ _ _ _ _ hc hd _ _ _ hs
  · cases h with
    | vmStride hk => simp_all [vmStride]
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | ptrDiff _ hs => rw [hp, hq] at hs; exact sameObj_disjoint_none _ _ _ _ _ _ _ _ hc hd _ _ _ hs

/-- No relation has an operand with empty provenance, in either order:
`Mem.SameObj` has no rule for `.addr`. -/
theorem sameObj_addr_none (m m' : Mem) (a : BitVec 64) (q : Ptr) (bk : BlockId) (o₁ o₂ : Nat) :
    ¬ Mem.SameObj m (.addr a) q m' bk o₁ o₂ ∧ ¬ Mem.SameObj m q (.addr a) m' bk o₁ o₂ :=
  ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- **Empty provenance, at the consumers**: an operand with empty
provenance (a reconstruction with no candidate, `Mem.IntToPtr.none`, or
null, `.addr 0`), against anything, in either order, has no step of `<`
or `-` (6.3.2.3p3, 6.5.8p5, 6.5.6p9). -/
theorem rel_addr_none (m m' : Mem) (a : BitVec 64) (q : Ptr) (r' : RExpr) :
    ¬ Red ctxA (cmpR .lt (.addr a) q) m r' m' ∧ ¬ Red ctxA (cmpR .lt q (.addr a)) m r' m' ∧
      ¬ Red ctxA (subR (.addr a) q) m r' m' ∧ ¬ Red ctxA (subR q (.addr a)) m r' m' := by
  have hn : m.norm (.addr a) = .addr a := rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals first
    | (cases h with
        | vmStride hk => simp_all [vmStride]
        | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
        | cmpFlt hf => simp [cmpFltOf] at hf
        | cmpCplx ho => simp at ho
        | cmpNullptr ho => simp at ho
        | ptrEq ho => simp at ho
        | ptrRel _ _ hs => rw [hn] at hs; first | exact (sameObj_addr_none _ _ _ _ _ _ _).1 hs
                                                | exact (sameObj_addr_none _ _ _ _ _ _ _).2 hs)
    | (cases h with
        | vmStride hk => simp_all [vmStride]
        | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
        | ptrDiff _ hs => rw [hn] at hs; first | exact (sameObj_addr_none _ _ _ _ _ _ _).1 hs
                                               | exact (sameObj_addr_none _ _ _ _ _ _ _).2 hs)

/-! ### The environment's returns and lifetimes -/

/-- **Two returns of `&x`'s address** from the environment (`OfAbi.ptr`)
are the ambiguities 0 and 1, which `<` links; a third, after the class is
committed to `x` through the second (a direct `Mem.commit`, standing for
a use such as a load, `link_load_then_sub`), is the fresh identifier 2,
its own representative, with no recorded choice, while 0 and 1 still
normalise to `&x`; and a direct commit of 2 to `y` leaves 0 and 1 at
`&x`. -/
theorem abi_returns (T : Target) (cs : Array Composite) (es : Array EnumInfo) (c : Nat → AByte) :
    OfAbi T cs es (qm true 0 c) (.pointer intTy) (.mk 64 0x1000) (qm true 1 c) (.ptr (.amb 2 0 0 .whole)) ∧
      OfAbi T cs es (qm true 1 c) (.pointer intTy) (.mk 64 0x1000) (M2 c) (.ptr (.amb 2 0 1 .whole)) ∧
      Red ctxA (cmpR .lt (.amb 2 0 0 .whole) (.amb 2 0 1 .whole)) (M2 c) (.val (.int 0) []) ((M2 c).link 0 1) ∧
      OfAbi T cs es (((M2 c).link 0 1).commit (.amb 2 0 1 .whole) true) (.pointer intTy) (.mk 64 0x1000)
        (((M2 c).link 0 1).commit (.amb 2 0 1 .whole) true).bumpAmb (.ptr (.amb 2 0 2 .whole)) ∧
      (((M2 c).link 0 1).commit (.amb 2 0 1 .whole) true).bumpAmb.ambRep 2 = 2 ∧
      (((M2 c).link 0 1).commit (.amb 2 0 1 .whole) true).bumpAmb.choiceOf 2 = none ∧
      (((M2 c).link 0 1).commit (.amb 2 0 1 .whole) true).bumpAmb.norm (.amb 2 0 0 .whole) = .blk 0 0 .whole ∧
      (((M2 c).link 0 1).commit (.amb 2 0 1 .whole) true).bumpAmb.norm (.amb 2 0 1 .whole) = .blk 0 0 .whole ∧
      ((((M2 c).link 0 1).commit (.amb 2 0 1 .whole) true).bumpAmb.commit (.amb 2 0 2 .whole) false).norm (.amb 2 0 2 .whole) =
        .blk 2 16 .whole ∧
      ((((M2 c).link 0 1).commit (.amb 2 0 1 .whole) true).bumpAmb.commit (.amb 2 0 2 .whole) false).norm (.amb 2 0 0 .whole) =
        .blk 0 0 .whole ∧
      ((((M2 c).link 0 1).commit (.amb 2 0 1 .whole) true).bumpAmb.commit (.amb 2 0 2 .whole) false).norm (.amb 2 0 1 .whole) =
        .blk 0 0 .whole := by
  refine ⟨.ptr (q := intTy) (fun _ h => by cases h) (.two (b₁ := 2) (b₂ := 0) (by decide) (y_cand true 0 c) (x_cand_qm 0 c) rfl rfl),
    .ptr (q := intTy) (fun _ h => by cases h) (.two (b₁ := 2) (b₂ := 0) (by decide) (y_cand true 1 c) (x_cand_qm 1 c) rfl rfl),
    (boundary_rel c).1,
    .ptr (q := intTy) (fun _ h => by cases h) (.two (b₁ := 2) (b₂ := 0) (by decide) (y_cand true 2 c) (x_cand_qm 2 c) rfl rfl),
    by simp [Mem.bumpAmb, Mem.link, Mem.commit, Mem.choiceOf, M2, qm],
    by simp [Mem.bumpAmb, Mem.link, Mem.commit, Mem.choiceOf, M2, qm],
    by simp [Mem.bumpAmb, Mem.link, Mem.commit, Mem.choiceOf, Mem.norm, M2, qm],
    by simp [Mem.bumpAmb, Mem.link, Mem.commit, Mem.choiceOf, Mem.norm, M2, qm],
    by simp [Mem.bumpAmb, Mem.link, Mem.commit, Mem.choiceOf, Mem.norm, Mem.blockSize, M2, qm, yBlk],
    by simp [Mem.bumpAmb, Mem.link, Mem.commit, Mem.choiceOf, Mem.norm, M2, qm],
    by simp [Mem.bumpAmb, Mem.link, Mem.commit, Mem.choiceOf, Mem.norm, M2, qm]⟩

/-- `x` as a synthetic environment-heap block (owner `.envHeap`, so
`Mem.EnvOps.free` may free it; `Mem.EnvOps.alloc` would give a shared
block of alignment 1, so this one is built directly). -/
def xE : Block := { xBlk true with owner := .envHeap }

/-- `y` as a synthetic environment-heap block, as `xE`. -/
def yE : Block := { yBlk with owner := .envHeap }

/-- The boundary memory with `x` and `y` synthetic environment-heap blocks. -/
def ME (c : Nat → AByte) : Mem :=
  { M2 c with blocks := fun b => if b = 0 then some xE else if b = 2 then some yE else (M2 c).blocks b }

/-- **The environment frees `x` after the link** (`Mem.EnvOps.free`, 6.2.4p2).
The free keeps the class (`free_keeps_class`): the two linked, uncommitted pointers then
normalise to one past `y`, the surviving candidate, and `<` on them is 0
in `y`. Had a use committed the class to `x`, both normalise to `&x`,
which is dead (`free_keeps_class`), and `<` has no step, also with a block at `x`'s old address
(block 7, inserted by a synthetic `Mem.update`, not by an allocation:
provenance is the block, not the address). Right after the free, with no
such block, the same holds: `free_other_branches`. -/
theorem free_upper (c : Nat → AByte) (A : Nat → Prop) (r' : RExpr) (m' : Mem) :
    Mem.EnvOps A ((ME c).link 0 1) [.free 0x1000] (((ME c).link 0 1).free 0 xE) ∧
      (((ME c).link 0 1).free 0 xE).norm (.amb 2 0 0 .whole) = .blk 2 16 .whole ∧
      (((ME c).link 0 1).free 0 xE).norm (.amb 2 0 1 .whole) = .blk 2 16 .whole ∧
      Red ctxA (cmpR .lt (.amb 2 0 0 .whole) (.amb 2 0 1 .whole)) (((ME c).link 0 1).free 0 xE) (.val (.int 0) [])
        (((ME c).link 0 1).free 0 xE) ∧
      Mem.EnvOps A (((ME c).link 0 1).commit (.amb 2 0 1 .whole) true) [.free 0x1000]
        ((((ME c).link 0 1).commit (.amb 2 0 1 .whole) true).free 0 xE) ∧
      ¬ Red ctxA (cmpR .lt (.amb 2 0 0 .whole) (.amb 2 0 1 .whole))
        (((((ME c).link 0 1).commit (.amb 2 0 1 .whole) true).free 0 xE).update 7 { xE with born := 9 }) r' m' := by
  have h0 : (((ME c).link 0 1).free 0 xE).norm (.amb 2 0 0 .whole) = .blk 2 16 .whole := by
    simp [Mem.free, Mem.update, Mem.link, Mem.choiceOf, Mem.norm, Mem.aliveB, Mem.blockSize, ME, M2, qm, xE, xBlk, yE, yBlk]
  have h1 : (((ME c).link 0 1).free 0 xE).norm (.amb 2 0 1 .whole) = .blk 2 16 .whole := by
    simp [Mem.free, Mem.update, Mem.link, Mem.choiceOf, Mem.norm, Mem.aliveB, Mem.blockSize, ME, M2, qm, xE, xBlk, yE, yBlk]
  refine ⟨.free rfl rfl rfl rfl .nil, h0, h1, ?_, .free rfl rfl rfl rfl .nil, fun h => ?_⟩
  · exact .ptrRel (o₁ := 16) (o₂ := 16) (Or.inl rfl) noConflict_nil2
      (by rw [h0, h1]; exact .blk ⟨yE, by simp [Mem.free, Mem.update, Mem.link, ME, M2, qm], rfl, rfl⟩)
  · cases h with
    | vmStride hk => simp_all [vmStride]
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | cmpFlt hf => simp [cmpFltOf] at hf
    | cmpCplx ho => simp at ho
    | cmpNullptr ho => simp at ho
    | ptrEq ho => simp at ho
    | ptrRel _ _ hs =>
      simp [Mem.free, Mem.update, Mem.link, Mem.commit, Mem.choiceOf, Mem.norm, ME, M2, qm] at hs
      cases hs with
      | blk hl =>
        obtain ⟨blk, hb, ha, -⟩ := hl
        simp at hb
        subst hb; exact absurd ha (by decide)

/-- **The free keeps the class and its choice**: `Mem.free` (the
operation `Mem.EnvOps.free` applies, whose witnesses are in `free_upper`
and `free_other_branches`) leaves `ambRep` and `ambChoice` as they were,
in both branches; after freeing `x`, identifier 1 is still in 0's class
with no choice; committed to `x` first, the class keeps that choice, both
aliases normalise to `&x`, and `x` is dead. -/
theorem free_keeps_class (c : Nat → AByte) :
    (((ME c).link 0 1).free 0 xE).ambRep = ((ME c).link 0 1).ambRep ∧
      (((ME c).link 0 1).free 0 xE).ambChoice = ((ME c).link 0 1).ambChoice ∧
      ((((ME c).link 0 1).commit (.amb 2 0 1 .whole) true).free 0 xE).ambRep =
        (((ME c).link 0 1).commit (.amb 2 0 1 .whole) true).ambRep ∧
      ((((ME c).link 0 1).commit (.amb 2 0 1 .whole) true).free 0 xE).ambChoice =
        (((ME c).link 0 1).commit (.amb 2 0 1 .whole) true).ambChoice ∧
      (((ME c).link 0 1).free 0 xE).ambRep 1 = 0 ∧
      (((ME c).link 0 1).free 0 xE).choiceOf 1 = none ∧
      ((((ME c).link 0 1).commit (.amb 2 0 1 .whole) true).free 0 xE).choiceOf 0 = some true ∧
      ((((ME c).link 0 1).commit (.amb 2 0 1 .whole) true).free 0 xE).norm (.amb 2 0 0 .whole) = .blk 0 0 .whole ∧
      ((((ME c).link 0 1).commit (.amb 2 0 1 .whole) true).free 0 xE).norm (.amb 2 0 1 .whole) = .blk 0 0 .whole ∧
      ¬ ((((ME c).link 0 1).commit (.amb 2 0 1 .whole) true).free 0 xE).isLiveObject 0 := by
  refine ⟨rfl, rfl, rfl, rfl, by simp [Mem.free, Mem.update, Mem.link, ME, M2, qm],
    by simp [Mem.free, Mem.update, Mem.link, Mem.choiceOf, ME, M2, qm],
    by simp [Mem.free, Mem.update, Mem.link, Mem.commit, Mem.choiceOf, ME, M2, qm],
    by simp [Mem.free, Mem.update, Mem.link, Mem.commit, Mem.choiceOf, Mem.norm, ME, M2, qm],
    by simp [Mem.free, Mem.update, Mem.link, Mem.commit, Mem.choiceOf, Mem.norm, ME, M2, qm],
    fun ⟨blk, hb, ha, _⟩ => ?_⟩
  simp [Mem.free, Mem.update, Mem.link, Mem.commit, ME, M2, qm] at hb; subst hb; simp at ha

/-- No `<` on a pointer pair that normalises to two pointers into a dead
block. -/
theorem lt_dead_none (m m' : Mem) (p q : Ptr) (b o₁ o₂ : Nat) (hp : m.norm p = .blk b o₁ .whole) (hq : m.norm q = .blk b o₂ .whole)
    (hd : ¬ m.isLiveObject b) (r' : RExpr) : ¬ Red ctxA (cmpR .lt p q) m r' m' := by
  intro h
  cases h with
  | vmStride hk => simp_all [vmStride]
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | cmpFlt hf => simp [cmpFltOf] at hf
  | cmpCplx ho => simp at ho
  | cmpNullptr ho => simp at ho
  | ptrEq ho => simp at ho
  | ptrRel _ _ hs => rw [hp, hq] at hs; cases hs with | blk hl => exact hd hl

/-- **The other lifetime branches** (6.2.4p2). Right after the free of
`x`, the class committed to `x` has no `<` step; with `y` freed instead,
the unchosen linked pair normalises to `&x`, the surviving upper
candidate, and `<` is 0 there; with both freed, neither normalises into a
live object and `<` has no step. -/
theorem free_other_branches (c : Nat → AByte) (A : Nat → Prop) (r' : RExpr) (m' : Mem) :
    ¬ Red ctxA (cmpR .lt (.amb 2 0 0 .whole) (.amb 2 0 1 .whole)) ((((ME c).link 0 1).commit (.amb 2 0 1 .whole) true).free 0 xE) r' m' ∧
      Mem.EnvOps A ((ME c).link 0 1) [.free 0x0ff0] (((ME c).link 0 1).free 2 yE) ∧
      (((ME c).link 0 1).free 2 yE).norm (.amb 2 0 0 .whole) = .blk 0 0 .whole ∧
      (((ME c).link 0 1).free 2 yE).norm (.amb 2 0 1 .whole) = .blk 0 0 .whole ∧
      Red ctxA (cmpR .lt (.amb 2 0 0 .whole) (.amb 2 0 1 .whole)) (((ME c).link 0 1).free 2 yE) (.val (.int 0) [])
        (((ME c).link 0 1).free 2 yE) ∧
      Mem.EnvOps A ((ME c).link 0 1) [.free 0x1000, .free 0x0ff0]
        ((((ME c).link 0 1).free 0 xE).free 2 yE) ∧
      ¬ Red ctxA (cmpR .lt (.amb 2 0 0 .whole) (.amb 2 0 1 .whole)) ((((ME c).link 0 1).free 0 xE).free 2 yE) r' m' := by
  have hy0 : (((ME c).link 0 1).free 2 yE).norm (.amb 2 0 0 .whole) = .blk 0 0 .whole := by
    simp [Mem.free, Mem.update, Mem.link, Mem.choiceOf, Mem.norm, Mem.aliveB, ME, M2, qm, xE, xBlk, yE, yBlk]
  have hy1 : (((ME c).link 0 1).free 2 yE).norm (.amb 2 0 1 .whole) = .blk 0 0 .whole := by
    simp [Mem.free, Mem.update, Mem.link, Mem.choiceOf, Mem.norm, Mem.aliveB, ME, M2, qm, xE, xBlk, yE, yBlk]
  refine ⟨lt_dead_none ((((ME c).link 0 1).commit (.amb 2 0 1 .whole) true).free 0 xE) m' (.amb 2 0 0 .whole) (.amb 2 0 1 .whole) 0 0 0
      (by simp [Mem.free, Mem.update, Mem.link, Mem.commit, Mem.choiceOf, Mem.norm, ME, M2, qm])
      (by simp [Mem.free, Mem.update, Mem.link, Mem.commit, Mem.choiceOf, Mem.norm, ME, M2, qm])
      (fun ⟨blk, hb, ha, _⟩ => (by
        simp [Mem.free, Mem.update, Mem.link, Mem.commit, ME, M2, qm] at hb; subst hb; simp at ha)) r',
    .free rfl rfl rfl rfl .nil, hy0, hy1,
    .ptrRel (o₁ := 0) (o₂ := 0) (Or.inl rfl) noConflict_nil2
      (by rw [hy0, hy1]; exact .blk ⟨xE, by simp [Mem.free, Mem.update, Mem.link, ME, M2, qm], rfl, rfl⟩),
    .free rfl rfl rfl rfl (.free rfl rfl rfl rfl .nil),
    lt_dead_none ((((ME c).link 0 1).free 0 xE).free 2 yE) m' (.amb 2 0 0 .whole) (.amb 2 0 1 .whole) 2 16 16
      (by simp [Mem.free, Mem.update, Mem.link, Mem.choiceOf, Mem.norm, Mem.aliveB, Mem.blockSize, ME, M2, qm,
        xE, xBlk, yE, yBlk])
      (by simp [Mem.free, Mem.update, Mem.link, Mem.choiceOf, Mem.norm, Mem.aliveB, Mem.blockSize, ME, M2, qm,
        xE, xBlk, yE, yBlk])
      (fun ⟨blk, hb, ha, _⟩ => (by
        simp [Mem.free, Mem.update, Mem.link, ME, M2, qm] at hb; subst hb; simp at ha)) r'⟩

end VerifiedCC.C.SemTestsPtrBytesRed
