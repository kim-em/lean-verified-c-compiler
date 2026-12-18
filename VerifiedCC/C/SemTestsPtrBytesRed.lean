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
`VerifiedCC.C.SemTestsPtrBytes`. Every theorem is about the step itself,
with every result where it says *every*.

* At the boundary of `y` (block 2) and `x` (block 0), two distinct
  ambiguities with the same candidates (`qm true 2 c`, identifiers 0 and
  1): `<` is 0 and `<=` is 1, `-` is 0, each linking them
  (`boundary_rel`, `boundary_diff`), while `==` relates the same
  addresses without linking (`boundary_eq_no_link`).
* After the link, a load through the second (not its class's
  representative) picks `x` for both, so the first minus one element has
  no step (`link_load_then_sub`); a subtraction from the second picks
  `y` for both, so a load through the first has no step
  (`link_sub_then_load`). Linking a class of two redirects both
  (`link_merges_class`).
* With `z` (block 3) just above `x`, the start of `x` and one past it,
  each reconstructed as an ambiguity and each linked to a second
  identifier (`tmL`): their difference is `1` and `-1` elements in the
  two orders, every result commits both classes to `x`, and all four
  pointers then normalise into `x` (`shared_diff`,
  `shared_sameObj_every`); a byte delta that is no multiple of the
  element size, or a zero element size, has no step
  (`shared_diff_nondivisible`, `shared_diff_zero_scale`).
* Threaded commitments: with the class of one past `x` committed to `x`,
  the comparison through an alias commits the other to `x` too
  (`alias_shared_choice`); committed to `z`, it has no step in either
  order (`alias_other_choice`); ambiguities with no common candidate are
  never related, whatever their choices (`sameObj_disjoint_none`); and
  ambiguities sharing one candidate, either already committed, are not
  related by the crossed rules (`sameObj_crossed_committed_none`).
* The environment's returns (`Mem.OfAbi.ptr`): two returns of `&x`'s
  address are distinct ambiguities, related by a link; a third, after a
  use picked `x`, is a fresh one, its own representative with no choice
  (`abi_returns`). With `x` dead, the linked, uncommitted pointers
  normalise to one past `y`, and one committed to `x` is dead
  (`dead_upper`).
-/

namespace VerifiedCC.C.SemTestsPtrBytesRed

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsMultidim VerifiedCC.C.SemTestsPtrBytes

/-- `p op q` for two pointer operands, already evaluated. -/
def cmpR (o : CmpOp) (p q : Ptr) : RExpr :=
  .op (.cmp o .pointer decayM decayM false) intTy [.val (.ptr p) [], .val (.ptr q) []]

/-- `p - q` in elements of `sz` bytes, of type `long`. -/
def subR (sz : Nat) (p q : Ptr) : RExpr := .op (.ptrDiff decayM decayM sz) longTy [.val (.ptr p) [], .val (.ptr q) []]

/-- `p - n` in elements of 4 bytes. -/
def decR (p : Ptr) (n : Int) : RExpr :=
  .op (.ptrAdd decayM (ex (.intConst 0)) 4 true) intTy [.val (.ptr p) [], .val (.int n) []]

/-- The memory after two reconstructed loads at the boundary. -/
abbrev M2 (c : Nat → AByte) : Mem := qm true 2 c

theorem x_live (m : Mem) (h : m.blocks 0 = some (xBlk true)) : m.isLiveObject 0 := ⟨_, h, rfl, rfl⟩

/-! ### The boundary pair -/

/-- **`<`, `<=` and `-` on the two boundary ambiguities**: 0, 1 and 0,
and the memory links them; **every** step of `<` is that one. -/
theorem boundary_rel (c : Nat → AByte) :
    Red ctxA (cmpR .lt (.amb 2 0 0) (.amb 2 0 1)) (M2 c) (.val (.int 0) []) ((M2 c).link 0 1) ∧
      Red ctxA (cmpR .le (.amb 2 0 0) (.amb 2 0 1)) (M2 c) (.val (.int 1) []) ((M2 c).link 0 1) ∧
      ∀ r' m', Red ctxA (cmpR .lt (.amb 2 0 0) (.amb 2 0 1)) (M2 c) r' m' →
        r' = .val (.int 0) [] ∧ m' = (M2 c).link 0 1 := by
  have hs := (sameObj_distinct_amb (M2 c) 2 0 0 1 (by decide) rfl rfl (x_live _ rfl)).1
  refine ⟨.ptrRel (o₁ := 0) (o₂ := 0) (Or.inl rfl) noConflict_nil2 hs,
    .ptrRel (o₁ := 0) (o₂ := 0) (Or.inr (Or.inr (Or.inl rfl))) noConflict_nil2 hs, fun r' m' h => ?_⟩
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
    Red ctxA (subR 4 (.amb 2 0 0) (.amb 2 0 1)) (M2 c) (.val (.int 0) []) ((M2 c).link 0 1) :=
  .ptrDiff (k := .long) (sz := 4) (o₁ := 0) (o₂ := 0) noConflict_nil2
    (sameObj_distinct_amb (M2 c) 2 0 0 1 (by decide) rfl rfl (x_live _ rfl)).1 (by decide) (by decide) rfl (by decide)

/-- **The equality control**: `==` on the same two values is 1, and the
memory keeps both identifiers apart (no link, no choice): 6.5.9p6 compares
addresses, which does not tell the candidates apart. -/
theorem boundary_eq_no_link (c : Nat → AByte) :
    ∃ m', Red ctxA (cmpR .eq (.amb 2 0 0) (.amb 2 0 1)) (M2 c) (.val (.int 1) []) m' ∧
      m'.ambRep = id ∧ m'.choiceOf 0 = none ∧ m'.choiceOf 1 = none :=
  by
    have h := Red.ptrEq (X := ctxA) (o := .eq) (a := decayM) (b := decayM) (fe := false) (ty := intTy)
      (p := .amb 2 0 0) (q := .amb 2 0 1) (f₁ := []) (f₂ := []) (m := M2 c) (r := true) (Or.inl rfl) noConflict_nil2
      (show (M2 c).PtrEq (.amb 2 0 0) (.amb 2 0 1) (0x1000 == 0x1000) from
        .known ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by simp) rfl rfl)
    exact ⟨_, h, rfl, rfl, rfl⟩

/-! ### Uses after the link -/

/-- **A load through the second picks `x` for the first**: the load
through `.amb 2 0 1`, whose representative after `link 0 1` is 0, reads
`x` and records the choice for the class, so the first normalises to
`&x` and the first minus one element has no step (6.5.6p8). -/
theorem link_load_then_sub (c : Nat → AByte) (r' : RExpr) (m'' : Mem) :
    ((M2 c).link 0 1).Load (.int 4 true) 4 (.amb 2 0 1) 0 0
      (((M2 c).link 0 1).commit (.amb 2 0 1) true) (.int 0) ∧
      (((M2 c).link 0 1).commit (.amb 2 0 1) true).norm (.amb 2 0 0) = .blk 0 0 ∧
      ¬ Red ctxA (decR (.amb 2 0 0) 1) (((M2 c).link 0 1).commit (.amb 2 0 1) true) r' m'' := by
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
through `.amb 2 0 1` is the last element of `y` and records the lower
choice for the class, so the first normalises to one past `y` and a
load through it has no step (6.5.3.2p4). -/
theorem link_sub_then_load (c : Nat → AByte) (b : BlockId) (off : Nat) (m'' : Mem) (v : Val) :
    Red ctxA (decR (.amb 2 0 1) 1) ((M2 c).link 0 1) (.val (.ptr (.blk 2 12)) [])
      (((M2 c).link 0 1).commit (.amb 2 0 1) false) ∧
      (((M2 c).link 0 1).commit (.amb 2 0 1) false).norm (.amb 2 0 0) = .blk 2 16 ∧
      ¬ (((M2 c).link 0 1).commit (.amb 2 0 1) false).Load (.int 4 true) 4 (.amb 2 0 0) b off m'' v := by
  refine ⟨?_, by simp [Mem.link, Mem.commit, Mem.choiceOf, Mem.norm, Mem.blockSize, M2, qm, yBlk], ?_⟩
  · have := Red.ptrAdd (X := ctxA) (a := decayM) (i := ex (.intConst 0)) (sz := 4) (sub := true) (ty := intTy)
      (p := .amb 2 0 1) (n := 1) (f₁ := []) (f₂ := []) (m := (M2 c).link 0 1) (p' := .blk 2 12) noConflict_nil2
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
recorded through either is read through the other and through 1. -/
theorem link_merges_class (m : Mem) (hm : m.ambRep = fun k => if k = 2 then 0 else k)
    (h1 : m.ambChoice 1 = none) :
    (m.link 1 0).ambRep 0 = 1 ∧ (m.link 1 0).ambRep 2 = 1 ∧
      ((m.link 1 0).commit (.amb 2 0 2) true).choiceOf 0 = some true ∧
      ((m.link 1 0).commit (.amb 2 0 2) true).choiceOf 1 = some true := by
  simp [Mem.link, Mem.commit, Mem.choiceOf, hm, h1]

/-! ### Two ambiguities sharing one candidate -/

/-- `z`, block 3, `int`, exposed just above `x`. -/
def zBlk : Block := { xBlk true with addr := some 0x1004, born := 3 }

/-- `y`, `x`, `z` adjacent and exposed. The boundary of `y` and `x` was
reconstructed as identifiers 0 and 2 (one class, representative 0), that
of `x` and `z` as 1 and 3 (representative 1); `ch` gives the recorded
choices. -/
def tmL (ch : Nat → Option Bool) : Mem :=
  { blocks := fun b => if b = 0 then some (xBlk true) else if b = 2 then some yBlk
      else if b = 3 then some zBlk else none,
    next := 4, clock := 4, ambNext := 4, ambChoice := ch, vaSlots := fun _ _ => none,
    ambRep := fun k => if k = 2 then 0 else if k = 3 then 1 else k, vaLive := fun _ _ => false }

/-- **Every** relation of the start of `x` (`.amb 2 0 2`) and one past it
(`.amb 0 3 3`), in either order, neither class committed, is in `x` at
offsets 0 and 4, commits both classes to `x`, and then all four pointers
normalise into `x`. -/
theorem shared_sameObj_every (m' : Mem) (bk : BlockId) (o₁ o₂ : Nat) :
    (Mem.SameObj (tmL fun _ => none) (.amb 2 0 2) (.amb 0 3 3) m' bk o₁ o₂ →
      bk = 0 ∧ o₁ = 0 ∧ o₂ = 4 ∧ m'.norm (.amb 2 0 0) = .blk 0 0 ∧ m'.norm (.amb 2 0 2) = .blk 0 0 ∧
        m'.norm (.amb 0 3 1) = .blk 0 4 ∧ m'.norm (.amb 0 3 3) = .blk 0 4) ∧
    (Mem.SameObj (tmL fun _ => none) (.amb 0 3 3) (.amb 2 0 2) m' bk o₁ o₂ →
      bk = 0 ∧ o₁ = 4 ∧ o₂ = 0 ∧ m'.norm (.amb 2 0 0) = .blk 0 0 ∧ m'.norm (.amb 2 0 2) = .blk 0 0 ∧
        m'.norm (.amb 0 3 1) = .blk 0 4 ∧ m'.norm (.amb 0 3 3) = .blk 0 4) := by
  constructor <;> intro h <;> cases h <;>
    simp_all [Mem.commit, Mem.choiceOf, Mem.norm, Mem.blockSize, tmL, xBlk]

/-- **The difference of the start of `x` and one past it**, both
reconstructed and linked: `-1` and `1` element. -/
theorem shared_diff :
    Red ctxA (subR 4 (.amb 2 0 2) (.amb 0 3 3)) (tmL fun _ => none) (.val (.int (-1)) [])
        (((tmL fun _ => none).commit (.amb 2 0 2) true).commit (.amb 0 3 3) false) ∧
      Red ctxA (subR 4 (.amb 0 3 3) (.amb 2 0 2)) (tmL fun _ => none) (.val (.int 1) [])
        (((tmL fun _ => none).commit (.amb 0 3 3) false).commit (.amb 2 0 2) true) := by
  constructor
  · exact .ptrDiff (k := .long) (o₁ := 0) (o₂ := 4) noConflict_nil2
      (.ambUpLow (by decide) (by simp [Mem.choiceOf, tmL]) rfl (by decide) (x_live _ rfl)) (by decide) (by decide) rfl (by decide)
  · exact .ptrDiff (k := .long) (o₁ := 4) (o₂ := 0) noConflict_nil2
      (.ambLowUp (by decide) rfl rfl (by decide) (x_live _ rfl)) (by decide) (by decide) rfl (by decide)

/-- A byte delta of 4 is no whole number of 3-byte elements: no step. -/
theorem shared_diff_nondivisible (r' : RExpr) (m' : Mem) :
    ¬ Red ctxA (subR 3 (.amb 2 0 2) (.amb 0 3 3)) (tmL fun _ => none) r' m' := by
  intro h
  cases h with
  | vmStride hk => simp_all [vmStride]
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | ptrDiff _ hs _ hmod =>
    have := (shared_sameObj_every _ _ _ _).1 hs
    obtain ⟨-, rfl, rfl, -⟩ := this
    exact absurd hmod (by decide)

/-- An element size of 0 has no step. -/
theorem shared_diff_zero_scale (r' : RExpr) (m' : Mem) :
    ¬ Red ctxA (subR 0 (.amb 2 0 2) (.amb 0 3 3)) (tmL fun _ => none) r' m' := by
  intro h
  cases h with
  | vmStride hk => simp_all [vmStride]
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | ptrDiff _ _ hsz => exact absurd hsz (by decide)

/-! ### Threaded commitments -/

/-- **A shared choice through an alias**: the class of one past `x`
(representative 1) committed to `x`, so its alias `.amb 0 3 3` normalises
to `x + 1`; `<` against the unresolved start of `x` is 1 in this order
and 0 in the other, each committing the other class to `x`. -/
theorem alias_shared_choice :
    Red ctxA (cmpR .lt (.amb 2 0 2) (.amb 0 3 3)) (tmL fun k => if k = 1 then some false else none)
        (.val (.int 1) []) ((tmL fun k => if k = 1 then some false else none).commit (.amb 2 0 2) true) ∧
      Red ctxA (cmpR .lt (.amb 0 3 3) (.amb 2 0 2)) (tmL fun k => if k = 1 then some false else none)
        (.val (.int 0) []) ((tmL fun k => if k = 1 then some false else none).commit (.amb 2 0 2) true) := by
  have hn : (tmL fun k => if k = 1 then some false else none).norm (.amb 0 3 3) = .blk 0 4 := by
    simp [Mem.choiceOf, Mem.norm, Mem.blockSize, tmL, xBlk]
  have hu : (tmL fun k => if k = 1 then some false else none).norm (.amb 2 0 2) = .amb 2 0 2 := by
    simp [Mem.choiceOf, Mem.norm, Mem.aliveB, tmL, xBlk, yBlk]
  constructor
  · have := Red.ptrRel (X := ctxA) (o := .lt) (a := decayM) (b := decayM) (fe := false) (ty := intTy)
      (p := .amb 2 0 2) (q := .amb 0 3 3) (f₁ := []) (f₂ := [])
      (m := tmL fun k => if k = 1 then some false else none) (Or.inl rfl) noConflict_nil2
      (by rw [hn, hu]; exact .ambSecond (x_live _ rfl))
    exact this
  · have := Red.ptrRel (X := ctxA) (o := .lt) (a := decayM) (b := decayM) (fe := false) (ty := intTy)
      (p := .amb 0 3 3) (q := .amb 2 0 2) (f₁ := []) (f₂ := [])
      (m := tmL fun k => if k = 1 then some false else none) (Or.inl rfl) noConflict_nil2
      (by rw [hn, hu]; exact .secondAmb (x_live _ rfl))
    exact this

/-- **An incompatible choice through an alias**: the class of one past
`x` committed to `z`, so the alias normalises to `&z`; against the start
of `x`, `<` has no step in either order. -/
theorem alias_other_choice (r' : RExpr) (m' : Mem) :
    ¬ Red ctxA (cmpR .lt (.amb 2 0 2) (.amb 0 3 3)) (tmL fun k => if k = 1 then some true else none) r' m' ∧
      ¬ Red ctxA (cmpR .lt (.amb 0 3 3) (.amb 2 0 2)) (tmL fun k => if k = 1 then some true else none) r' m' := by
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
    (bk : BlockId) (o₁ o₂ : Nat) : ¬ Mem.SameObj m (.amb a b i) (.amb c d j) m' bk o₁ o₂ := by
  intro h; cases h <;> simp_all

/-- **The crossed rules ask both unresolved**: with either of `.amb a b i`
and `.amb b c j` already committed, neither `ambUpLow` nor `ambLowUp`
applies, in either order. -/
theorem sameObj_crossed_committed_none (m m' : Mem) (a b c i j : Nat) (hab : a ≠ b) (hbc : b ≠ c)
    (h : (∃ s, m.choiceOf i = some s) ∨ (∃ s, m.choiceOf j = some s)) (bk : BlockId) (o₁ o₂ : Nat) :
    ¬ Mem.SameObj m (.amb a b i) (.amb b c j) m' bk o₁ o₂ ∧
      ¬ Mem.SameObj m (.amb b c j) (.amb a b i) m' bk o₁ o₂ := by
  rcases h with ⟨s, hs⟩ | ⟨s, hs⟩ <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;> cases h <;> simp_all

/-! ### The environment's returns and lifetimes -/

/-- **Two returns of `&x`'s address** from the environment (`OfAbi.ptr`)
are the ambiguities 0 and 1, which `<` links; a third, after a load
through the second picked `x`, is the fresh identifier 2, its own
representative, with no recorded choice. -/
theorem abi_returns (T : Target) (cs : Array Composite) (es : Array EnumInfo) (c : Nat → AByte) :
    OfAbi T cs es (qm true 0 c) (.pointer intTy) (.mk 64 0x1000) (qm true 1 c) (.ptr (.amb 2 0 0)) ∧
      OfAbi T cs es (qm true 1 c) (.pointer intTy) (.mk 64 0x1000) (M2 c) (.ptr (.amb 2 0 1)) ∧
      Red ctxA (cmpR .lt (.amb 2 0 0) (.amb 2 0 1)) (M2 c) (.val (.int 0) []) ((M2 c).link 0 1) ∧
      OfAbi T cs es (((M2 c).link 0 1).commit (.amb 2 0 1) true) (.pointer intTy) (.mk 64 0x1000)
        (((M2 c).link 0 1).commit (.amb 2 0 1) true).bumpAmb (.ptr (.amb 2 0 2)) ∧
      (((M2 c).link 0 1).commit (.amb 2 0 1) true).bumpAmb.ambRep 2 = 2 ∧
      (((M2 c).link 0 1).commit (.amb 2 0 1) true).bumpAmb.choiceOf 2 = none := by
  refine ⟨.ptr (q := intTy) (fun _ h => by cases h) (.two (b₁ := 2) (b₂ := 0) (by decide) (y_cand true 0 c) (x_cand_qm 0 c) rfl rfl),
    .ptr (q := intTy) (fun _ h => by cases h) (.two (b₁ := 2) (b₂ := 0) (by decide) (y_cand true 1 c) (x_cand_qm 1 c) rfl rfl),
    (boundary_rel c).1,
    .ptr (q := intTy) (fun _ h => by cases h) (.two (b₁ := 2) (b₂ := 0) (by decide) (y_cand true 2 c) (x_cand_qm 2 c) rfl rfl),
    by simp [Mem.bumpAmb, Mem.link, Mem.commit, Mem.choiceOf, M2, qm],
    by simp [Mem.bumpAmb, Mem.link, Mem.commit, Mem.choiceOf, M2, qm]⟩

/-- `x` dead (its lifetime ended, 6.2.4p2). -/
def M2D (c : Nat → AByte) : Mem :=
  { M2 c with blocks := fun b => if b = 0 then some { xBlk true with alive := false, died := some 3 }
      else (M2 c).blocks b }

/-- **With `x` dead**, the two linked, uncommitted boundary pointers
normalise to one past `y`, the surviving candidate; one whose class
committed to `x` normalises to `&x`, which is dead, so no access through
it resolves. -/
theorem dead_upper (c : Nat → AByte) (n al : Nat) (b : BlockId) (off : Nat) :
    ((M2D c).link 0 1).norm (.amb 2 0 0) = .blk 2 16 ∧ ((M2D c).link 0 1).norm (.amb 2 0 1) = .blk 2 16 ∧
      (((M2D c).link 0 1).commit (.amb 2 0 1) true).norm (.amb 2 0 0) = .blk 0 0 ∧
      ¬ Mem.Resolve (((M2D c).link 0 1).commit (.amb 2 0 1) true) (.blk 0 0) n al b off := by
  refine ⟨by simp [Mem.link, Mem.choiceOf, Mem.norm, Mem.aliveB, Mem.blockSize, M2D, qm, xBlk, yBlk],
    by simp [Mem.link, Mem.choiceOf, Mem.norm, Mem.aliveB, Mem.blockSize, M2D, qm, xBlk, yBlk],
    by simp [Mem.link, Mem.commit, Mem.choiceOf, Mem.norm, M2D, qm], fun h => ?_⟩
  cases h with
  | blk hb ha => simp [Mem.link, Mem.commit, Mem.choiceOf, M2D, qm] at hb; subst hb; exact absurd ha (by decide)

end VerifiedCC.C.SemTestsPtrBytesRed
