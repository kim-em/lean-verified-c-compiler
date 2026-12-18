/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsOverflow

/-!
# Regression tests of the C semantics: `__builtin_memcpy`

Definitions-only tests, like the earlier `SemTests*.lean` (whose fixtures
they reuse), of `__builtin_memcpy(d, s, n)` (`Red.memcpy`; C17 7.24.2.1);
`scripts/mutation_check.py` checks that they reject their mutations:

* the copy: `memcpy_copies` (the abstract bytes, so a pointer's fragments
  and an indeterminate byte are copied as they are; the value is `d`; the
  copy's accesses are not in the value's footprint), `memcpy_partial`
  (a part of the source at one offset to another offset of the
  destination, the destination's other bytes unchanged),
  `memcpy_adjacent_ok` (ranges that touch but do not overlap, the
  destination above the source and below it),
  `memcpy_count_settled` (the count's side effect is settled on return);
* the empty copy: `memcpy_zero_past_ok` (a pointer just past an object),
  `memcpy_zero_beyond_ub` (a pointer further on is undefined),
  `memcpy_zero_null_ub` (a null pointer is undefined also for 0 bytes,
  7.24.1p2), `memcpy_zero_null_src_ub` (the same for the source),
  `memcpy_zero_keeps_amb` (an ambiguous pointer keeps both of its
  blocks, so a later `p - 1` is defined), `memcpy_zero_amb_lo_ok` (an
  ambiguous pointer just past a writable object and at the start of a
  read-only one is a valid destination), `memcpy_zero_result` (the value
  is `d`, the operands settled, the memory unchanged),
  `memcpy_zero_readonly_ub` (a `const` destination is an invalid
  argument, 7.1.4p1);
* ambiguous pointers: `chain_casts` (the integer-to-pointer casts that
  give two ambiguous pointers along three adjacent objects) and
  `memcpy_commits_amb` (a copy picks the upper block of each);
* undefined copies: `memcpy_overlap_ub`, `memcpy_oob_ub` (the
  destination's range), `memcpy_src_oob_ub` (the source's range),
  `memcpy_readonly_ub`, `memcpy_dead_ub`, `memcpy_conflict_ub` and
  `memcpy_count_conflict_ub` (`memcpy(d + i, s, i++)`);
* the slice: `memcpy_unfolds`, `memcpy_inSlice`, and
  `memcpy_volatile_dst_ub`, `memcpy_volatile_src_ub` (an object defined
  `volatile`, passed through a cast to `void *`: a copy of its bytes is
  undefined, C17 6.7.3p6, `RedUB.volCopy`) and `memcpy_volatile_zero_ok`.
-/

namespace VerifiedCC.C.SemTestsMemcpy

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsOverflow

def voidTy : QualType := .mk .void {} none
def voidPtrTy : QualType := .mk (.pointer voidTy) {} none
def cvoidPtrTy : QualType := .mk (.pointer (.mk .void { const := true } none)) {} none

/-- A pointer operand of type `pt` (only the node matters to the rules). -/
def ptrArg (x : String) (pt : QualType) : Ast.Expr := .mk (.var (.local x)) pt .rvalue default

/-- `__builtin_memcpy(d, s, n)` with `d` and `s` of types `dt` and `st`. -/
def mcN (dt : QualType := voidPtrTy) (st : QualType := cvoidPtrTy) : ExprNode :=
  .builtin .memcpy ⟨[ptrArg "d" dt, ptrArg "s" st, ex (.intConst 0)]⟩ "__builtin_memcpy" false

/-- The redex with evaluated operands. -/
def mcR (d s : Ptr) (n : Int) (fd : Footprint := []) (fs : Footprint := []) (node : ExprNode := mcN)
    (fn : Footprint := []) : RExpr :=
  .op node voidPtrTy [.val (.ptr d) fd, .val (.ptr s) fs, .val (.int n) fn]

/-- The source's bytes: the eight fragments of a pointer to block 2, an
indeterminate byte, then integers. -/
def srcBytes (j : Nat) : AByte := if j < 8 then .frag (.blk 2 0) j else if j = 8 then .undef else .int 7

/-- A live object of 16 bytes holding `bytes`, writable or not. -/
def obj16 (bytes : Nat → AByte) (w : Bool := true) (vol : List (Nat × Nat) := []) : Block :=
  { size := 16, align := 8, contents := bytes, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object w, volatile := vol }

/-- Block 0 the source, block 1 the destination (zeros), block 2 the
object the copied pointer points to (writable when `upW`). -/
def mcMem (dstW : Bool := true) (dstAlive : Bool := true) (upW : Bool := true) : Mem :=
  { blocks := fun b =>
      if b = 0 then some (obj16 srcBytes)
      else if b = 1 then some { obj16 (fun _ => .int 0) dstW with alive := dstAlive }
      else if b = 2 then some (obj16 (fun _ => .int 0) upW)
      else none,
    next := 3, clock := 3, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

theorem aligned_one (m : Mem) (p : Ptr) : Mem.Aligned m p 1 := fun _ _ => Nat.mod_one _

/-- Operands that make no accesses do not conflict. -/
theorem noConflict_nil3 : NoConflict [[], [], []] := by
  rintro (_ | _ | _ | i) (_ | _ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all

/-- The memory after copying `n` bytes from block 0 at `os` to block 1 at `od`. -/
def copied (m : Mem) (od os n : Nat) : Mem :=
  match m.blocks 1, m.blocks 0 with
  | some bd, some bs => m.update 1 (Mem.setBytes bd od (Mem.getBytes bs os n))
  | _, _ => m

/-! ### The copy -/

/-- **The copy**: `__builtin_memcpy(d, s, 16)` copies the abstract bytes
(the pointer's fragments, the indeterminate byte and the integers), its
value is `d`, and its accesses are not in the value's footprint. -/
theorem memcpy_copies :
    Red ctxA (mcR (.blk 1 0) (.blk 0 0) 16) (mcMem) (.val (.ptr (.blk 1 0)) []) (copied mcMem 0 0 16) ∧
      ∀ j < 16, ((copied mcMem 0 0 16).blocks 1).map (·.contents j) = some (srcBytes j) := by
  refine ⟨?_, fun j hj => ?_⟩
  · exact .memcpy noConflict_nil3 (by decide) (.blk rfl rfl rfl (by decide) (aligned_one _ _))
      (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl rfl rfl (.inl (by decide))
  · simp [copied, mcMem, Mem.update, Mem.setBytes, Mem.getBytes, obj16, hj]

/-- A partial copy at unequal offsets, `memcpy(d + 3, s + 6, 4)`: the
destination's bytes 3 to 6 are the source's bytes 6 to 9 (two pointer
fragments, the indeterminate byte, an integer), and its other bytes are
unchanged. -/
theorem memcpy_partial :
    Red ctxA (mcR (.blk 1 3) (.blk 0 6) 4) (mcMem) (.val (.ptr (.blk 1 3)) []) (copied mcMem 3 6 4) ∧
      ((copied mcMem 3 6 4).blocks 1).map (fun blk => (List.range 16).map blk.contents) =
        some [.int 0, .int 0, .int 0, .frag (.blk 2 0) 6, .frag (.blk 2 0) 7, .undef, .int 7,
          .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0] := by
  refine ⟨?_, ?_⟩
  · exact .memcpy noConflict_nil3 (by decide) (.blk rfl rfl rfl (by decide) (aligned_one _ _))
      (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl rfl rfl (.inl (by decide))
  · simp [copied, mcMem, Mem.update, Mem.setBytes, Mem.getBytes, obj16, srcBytes, List.range, List.range.loop]

/-- Ranges of one object that touch but do not overlap are defined, the
destination above the source, `memcpy(p + 8, p, 8)`, and below it,
`memcpy(p, p + 8, 8)`. -/
theorem memcpy_adjacent_ok :
    (∃ r m', Red ctxA (mcR (.blk 0 8) (.blk 0 0) 8) mcMem r m') ∧
      ∃ r m', Red ctxA (mcR (.blk 0 0) (.blk 0 8) 8) mcMem r m' :=
  ⟨⟨_, _, .memcpy noConflict_nil3 (by decide) (.blk rfl rfl rfl (by decide) (aligned_one _ _))
    (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl rfl rfl (.inr (.inr (by decide)))⟩,
   ⟨_, _, .memcpy noConflict_nil3 (by decide) (.blk rfl rfl rfl (by decide) (aligned_one _ _))
    (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl rfl rfl (.inr (.inl (by decide)))⟩⟩

/-- A write in the count, `memcpy(d, s, i++)` (`i` in block 3), does not
conflict with the pointers, and is settled when the builtin returns. -/
theorem memcpy_count_settled :
    Red ctxA (mcR (.blk 1 0) (.blk 0 0) 4 [] [] mcN [⟨true, 3, 0, 4, false, false, false, .plain⟩]) mcMem
      (.val (.ptr (.blk 1 0)) [⟨true, 3, 0, 4, true, true, false, .plain⟩]) (copied mcMem 0 0 4) := by
  refine .memcpy ?_ (by decide) (.blk rfl rfl rfl (by decide) (aligned_one _ _))
    (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl rfl rfl (.inl (by decide))
  rintro (_ | _ | _ | i) (_ | _ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all

/-! ### The empty copy -/

/-- Copying 0 bytes to just past an object is defined. -/
theorem memcpy_zero_past_ok :
    ∃ r m', Red ctxA (mcR (.blk 1 16) (.blk 0 0) 0) mcMem r m' :=
  ⟨_, _, .memcpyZero noConflict_nil3 rfl (.blk rfl rfl rfl (by decide)) (.blk rfl rfl rfl (by decide)) rfl rfl⟩

/-- Copying 0 bytes to a pointer beyond just past an object is undefined
(7.24.1p2). -/
theorem memcpy_zero_beyond_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 1 17) (.blk 0 0) 0) mcMem r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd =>
    cases hd with
    | blk hb _ _ hs =>
      simp only [mcMem] at hb
      simp at hb; subst hb
      simp [obj16] at hs

/-- Copying 0 bytes to a null pointer is undefined (C17 7.24.1p2): the
redex is in the slice and has no step. -/
theorem memcpy_zero_null_ub :
    RedInSlice T (mcR (.addr 0) (.blk 0 0) 0) ∧ ¬ ∃ r m', Red ctxA (mcR (.addr 0) (.blk 0 0) 0) mcMem r m' := by
  refine ⟨⟨by simp [RExpr.done], trivial⟩, ?_⟩
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ _ hd => cases hd
  | memcpyZero _ _ hd => cases hd

/-- Copying 0 bytes from a null pointer, to a valid destination, is
undefined too (7.24.1p2). -/
theorem memcpy_zero_null_src_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 1 0) (.addr 0) 0) mcMem r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ _ hs => cases hs

/-- An empty copy, `memcpy(d, s, i++)` with `n` 0: its value is `d`, the
count's write is settled on return, and the memory is unchanged. -/
theorem memcpy_zero_result :
    (∃ r m', Red ctxA (mcR (.blk 1 0) (.blk 0 0) 0 [] [] mcN [⟨true, 3, 0, 4, false, false, false, .plain⟩]) mcMem r m') ∧
      ∀ r m', Red ctxA (mcR (.blk 1 0) (.blk 0 0) 0 [] [] mcN [⟨true, 3, 0, 4, false, false, false, .plain⟩]) mcMem r m' →
        r = .val (.ptr (.blk 1 0)) [⟨true, 3, 0, 4, true, true, false, .plain⟩] ∧ m' = mcMem := by
  refine ⟨⟨_, _, .memcpyZero ?_ rfl (.blk rfl rfl rfl (by decide)) (.blk rfl rfl rfl (by decide)) rfl rfl⟩,
    fun r m' h => ?_⟩
  · rintro (_ | _ | _ | i) (_ | _ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all
  · cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | memcpy _ hn => simp at hn
    | memcpyZero => exact ⟨rfl, rfl⟩

/-- **An empty copy picks no block.** `p`, ambiguous between the end of
block 1 and the start of block 2 (an integer-to-pointer cast at their
common address), is valid for `memcpy(p, s, 0)`, and the copy leaves it
ambiguous: whatever step the copy takes, `p - 1` is then defined (into
block 1), as it is without the copy. -/
theorem memcpy_zero_keeps_amb :
    (∃ r m', Red ctxA (mcR (.amb 1 2 0) (.blk 0 0) 0) mcMem r m') ∧
      ∀ r m', Red ctxA (mcR (.amb 1 2 0) (.blk 0 0) 0) mcMem r m' →
        Mem.PtrAdd m' (m'.norm (.amb 1 2 0)) (-1) (.blk 1 15) := by
  refine ⟨⟨_, _, .memcpyZero noConflict_nil3 rfl (.ambHi rfl rfl rfl) (.blk rfl rfl rfl (by decide)) rfl rfl⟩,
    fun r m' h => ?_⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero =>
    show Mem.PtrAdd mcMem (.amb 1 2 0) (-1) (.blk 1 15)
    exact .ambDown (blk := { obj16 (fun _ => .int 0) true with alive := true }) rfl rfl (by decide) (by decide)

/-- **An empty copy may take an ambiguous destination as just past its
lower object.** `p`, ambiguous between the end of block 1 (writable) and
the start of block 2 (read-only), is a valid destination for
`memcpy(p, s, 0)` (just past block 1); no byte is accessed, so the
read-only block 2 is never picked. -/
theorem memcpy_zero_amb_lo_ok : ∃ r m', Red ctxA (mcR (.amb 1 2 0) (.blk 0 0) 0) (mcMem true true false) r m' :=
  ⟨_, _, .memcpyZero noConflict_nil3 rfl (.ambLo rfl rfl rfl) (.blk rfl rfl rfl (by decide)) rfl rfl⟩

/-- Copying 0 bytes into an object defined `const` is undefined: a
pointer to storage that cannot be modified is an invalid argument for the
destination (C17 7.1.4p1), even when nothing is written. -/
theorem memcpy_zero_readonly_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 1 0) (.blk 0 0) 0) (mcMem false) r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd _ hb hw =>
    cases hd
    simp only [mcMem] at hb
    simp at hb; subst hb
    simp [obj16, Block.isWritable] at hw

/-! ### Ambiguous pointers -/

/-- `mcMem` with its blocks exposed and placed one after another: block
2 at 0x1000, block 1 at 0x1010, block 0 at 0x1020; two
integer-to-pointer casts have been made (`ambNext`). -/
def chainMem (next : Nat := 2) : Mem :=
  { mcMem with
    blocks := fun b => (mcMem.blocks b).map fun blk =>
      { blk with addr := some (0x1000 + 16 * (2 - b)), exposed := true }
    ambNext := next }

/-- The layout of `chainMem` is reachable: the cast of 0x1010, the first,
gives `.amb 2 1 0` (just past block 2, the start of block 1), and the cast
of 0x1020, the second, gives `.amb 1 0 1` (`Mem.IntToPtr.two`). -/
theorem chain_casts :
    Mem.IntToPtr (chainMem 0) 0x1010 (.amb 2 1 0) ∧ Mem.IntToPtr (chainMem 1) 0x1020 (.amb 1 0 1) :=
  ⟨.two (by decide) ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
      ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩ rfl rfl,
   .two (by decide) ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
      ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩ rfl rfl⟩

/-- **A copy picks the upper blocks.** In `chainMem`, `d` is `.amb 2 1 0`
and `s` is `.amb 1 0 1` (`chain_casts`): a copy of 16 bytes accesses the
upper block of each, block 1 from block 0, and afterwards both resolve to
it (`Mem.commit`, the first-use rule). -/
theorem memcpy_commits_amb :
    (∃ r m', Red ctxA (mcR (.amb 2 1 0) (.amb 1 0 1) 16) chainMem r m') ∧
      ∀ r m', Red ctxA (mcR (.amb 2 1 0) (.amb 1 0 1) 16) chainMem r m' →
        m'.norm (.amb 2 1 0) = .blk 1 0 ∧ m'.norm (.amb 1 0 1) = .blk 0 0 := by
  refine ⟨⟨_, _, .memcpy noConflict_nil3 (by decide) (.amb rfl rfl rfl (by decide) (aligned_one _ _))
    (.amb rfl rfl rfl (by decide) (aligned_one _ _)) rfl rfl rfl (.inl (by decide))⟩, fun r m' h => ?_⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy => constructor <;> rfl
  | memcpyZero _ hn => simp at hn

/-! ### Undefined copies -/

/-- Overlapping ranges are undefined (7.24.2.1p2): `memcpy(p + 4, p, 8)`. -/
theorem memcpy_overlap_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 0 4) (.blk 0 0) 8) mcMem r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ _ hd hs _ _ _ hov =>
    cases hd; cases hs
    rcases hov with h | h | h <;> simp at h
  | memcpyZero _ hn => simp at hn

/-- A copy past the end of the destination is undefined. -/
theorem memcpy_oob_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 1 1) (.blk 0 0) 16) mcMem r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ _ hd =>
    cases hd with
    | blk hb _ _ hsz =>
      simp only [mcMem] at hb
      simp at hb; subst hb
      simp [obj16] at hsz
  | memcpyZero _ hn => simp at hn

/-- A copy from past the end of the source, into a destination that
holds the bytes, is undefined (C17 7.24.1p1): `memcpy(d, s + 1, 16)`. -/
theorem memcpy_src_oob_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 1 0) (.blk 0 1) 16) mcMem r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ _ _ hs =>
    cases hs with
    | blk hb _ _ hsz =>
      simp only [mcMem] at hb
      simp at hb; subst hb
      simp [obj16] at hsz
  | memcpyZero _ hn => simp at hn

/-- A copy into an object defined `const` is undefined (6.7.3p6). -/
theorem memcpy_readonly_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 1 0) (.blk 0 0) 4) (mcMem false) r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ _ hd _ hb hw =>
    cases hd
    simp only [mcMem] at hb
    simp at hb; subst hb
    simp [obj16, Block.isWritable] at hw
  | memcpyZero _ hn => simp at hn

/-- A copy into a dead object is undefined (6.2.4p2). -/
theorem memcpy_dead_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 1 0) (.blk 0 0) 4) (mcMem true false) r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ _ hd =>
    cases hd with
    | blk hb ha =>
      simp only [mcMem] at hb
      simp at hb; subst hb
      simp at ha
  | memcpyZero _ hn => simp at hn

/-- Pointer operands whose accesses conflict (a write in one, a read of
the same object in the other) are undefined (C17 6.5p2): the operands are
unsequenced, as a call's arguments are. -/
theorem memcpy_conflict_ub (m m' : Mem) (r : RExpr) :
    ¬ Red ctxA (mcR (.blk 1 0) (.blk 0 0) 4 [⟨true, 2, 0, 4, false, false, false, .plain⟩] [⟨false, 2, 0, 4, false, false, false, .plain⟩]) m r m' := by
  intro h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy hnc =>
    exact hnc 0 1 _ _ (by decide) rfl rfl (by unfold Conflict Touch.Same; decide)
  | memcpyZero _ hn => simp at hn

/-- `memcpy(d + i, s, i++)` (`i` in block 3, the buffers disjoint) is
undefined (C17 6.5p2): the destination reads `i`, the count writes it,
and the operands are unsequenced. Also for 0 bytes. -/
theorem memcpy_count_conflict_ub (m m' : Mem) (r : RExpr) (n : Int) :
    ¬ Red ctxA (mcR (.blk 1 0) (.blk 0 0) n [⟨false, 3, 0, 4, false, false, false, .plain⟩] [] mcN [⟨true, 3, 0, 4, false, false, false, .plain⟩]) m r m' := by
  intro h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy hnc =>
    exact hnc 0 2 _ _ (by decide) rfl rfl (by unfold Conflict Touch.Same; decide)
  | memcpyZero hnc =>
    exact hnc 0 2 _ _ (by decide) rfl rfl (by unfold Conflict Touch.Same; decide)

/-! ### The slice -/

/-- The builtin unfolds to its three operands (`builtinKids`). -/
theorem memcpy_unfolds : kidsOf mcN = some [ptrArg "d" voidPtrTy, ptrArg "s" cvoidPtrTy, ex (.intConst 0)] := rfl

/-- The builtin is in the slice (`NodeInSlice`), so a copy with no step
is undefined, not stuck. -/
theorem memcpy_inSlice : NodeInSlice T mcN voidPtrTy := trivial

/-- A pointer to a `volatile int`. -/
def vintPtrTy : QualType := .mk (.pointer vintTy) {} none

/-- `__builtin_memcpy((void *)v, s, 16)` with `v` a `volatile int *`: the
call shape of a copy to an object defined `volatile`, through an explicit
cast to the builtin's `void *`. -/
def mcVolN : ExprNode :=
  .builtin .memcpy ⟨[.mk (.conv .pointerToPointer (ptrArg "v" vintPtrTy) true false) voidPtrTy .rvalue default,
    ptrArg "s" cvoidPtrTy, ex (.intConst 16)]⟩ "__builtin_memcpy" false

/-- `mcMem` with block 0 (the source) or block 1 (the destination)
defined `volatile`. -/
def mcVolMem (src : Bool) : Mem :=
  { mcMem with blocks := fun b =>
      if b = 0 then some (obj16 srcBytes true (if src then [(0, 16)] else []))
      else if b = 1 then some (obj16 (fun _ => .int 0) true (if src then [] else [(0, 16)]))
      else mcMem.blocks b }

/-- **A copy to an object defined `volatile` is undefined** (C17 6.7.3p6:
the bytes are accessed as `unsigned char` objects, as the model reads 7.24.1p3;
`RedUB.volCopy`), with the destination a `volatile int *` cast to
`void *`: the builtin is in the slice, and `Red.memcpy` has a step, but
the redex is undefined. -/
theorem memcpy_volatile_dst_ub :
    NodeInSlice T mcVolN voidPtrTy ∧
      Red ctxA (mcR (.blk 1 0) (.blk 0 0) 16 [] [] mcVolN) (mcVolMem false) (.val (.ptr (.blk 1 0)) [])
        (copied (mcVolMem false) 0 0 16) ∧
      RedUB ctxA (mcR (.blk 1 0) (.blk 0 0) 16 [] [] mcVolN) (mcVolMem false) :=
  ⟨trivial, .memcpy noConflict_nil3 (by decide) (.blk rfl rfl rfl (by decide) (aligned_one _ _))
    (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl rfl rfl (.inl (by decide)),
   .volCopy (q := .blk 1 0) (by decide) (.inl ⟨rfl, rfl⟩) (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl
     (show VolHit _ _ _ from ⟨by decide, (0, 16), List.mem_singleton_self _, by decide, by decide, by decide⟩)⟩

/-- The call with its pointer operands evaluated and its count, the
constant `16`, not yet. -/
def mcVolCall : RExpr :=
  .op mcVolN voidPtrTy [.val (.ptr (.blk 1 0)) [], .val (.ptr (.blk 0 0)) [], .src (ex (.intConst 16))]

theorem mcVolCall_no_conflict : ¬ ExprConflict mcVolCall := by
  rintro ⟨n, ty, kids, r', e', hp, i, j, ki, kj, -, hi, hj, x, hx, -⟩
  cases hp with
  | here =>
    have hki := List.mem_of_getElem? (unseqKids_getElem? hi)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hki
    rcases hki with rfl | rfl | rfl <;> simp [RExpr.touched] at hx
  | kid hk hp' =>
    have hk' := List.mem_of_getElem? hk
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk'
    rcases hk' with rfl | rfl | rfl <;> cases hp'

/-- **The call reaches the undefined copy**: the count's step gives the
redex of `memcpy_volatile_dst_ub`, which goes wrong (`Step.exprUBSome`). -/
theorem memcpy_volatile_dst_wrong (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step L2 E log (.expr mcVolCall c k actA stk (mcVolMem false)) none
        (.expr (mcR (.blk 1 0) (.blk 0 0) 16 [] [] mcVolN) c k actA stk (mcVolMem false)) ∧
      Step L2 E log (.expr (mcR (.blk 1 0) (.blk 0 0) 16 [] [] mcVolN) c k actA stk (mcVolMem false)) none .wrong :=
  ⟨.exprStep mcVolCall_no_conflict (.of_plug rfl (.kid (i := 2) rfl .here)) .intConst,
   .exprUBSome (r' := .hole []) (e' := .hole []) .here memcpy_volatile_dst_ub.2.2⟩

/-- **So is a copy from one.** -/
theorem memcpy_volatile_src_ub : RedUB ctxA (mcR (.blk 1 0) (.blk 0 0) 16) (mcVolMem true) :=
  .volCopy (q := .blk 0 0) (by decide) (.inr ⟨rfl, rfl⟩) (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl
    (show VolHit _ _ _ from ⟨by decide, (0, 16), List.mem_singleton_self _, by decide, by decide, by decide⟩)

/-- **A copy of 0 bytes accesses none**, and is not `RedUB.volCopy`. -/
theorem memcpy_volatile_zero_ok (h : RedUB ctxA (mcR (.blk 1 0) (.blk 0 0) 0) (mcVolMem false)) :
    ∃ m₁, Mem.RevealMore (mcVolMem false) m₁ ∧ ¬ ∃ r' m', Red ctxA (mcR (.blk 1 0) (.blk 0 0) 0) m₁ r' m' := by
  cases h with
  | placed hm _ hn => exact ⟨_, hm, hn⟩
  | picked _ hc => obtain ⟨_, _, _, _, ht, ha, -⟩ := hc; cases ht <;> cases ha
  | nullptrAccess _ hm hn => exact ⟨_, hm, hn⟩
  | bitField hm _ hn => exact ⟨_, hm, hn⟩
  | volBitField ha => cases ha
  | volVa ha => cases ha
  | volAgg ha _ _ hc => cases ha <;> cases hc
  | volObj ha => simp [accessed, mcR] at ha
  | volCopy hn => simp at hn

/-- **The copy of 0 bytes to a volatile object has its step**
(`Red.memcpyZero`): the destination, memory unchanged. -/
theorem memcpy_volatile_zero_steps :
    Red ctxA (mcR (.blk 1 0) (.blk 0 0) 0) (mcVolMem false) (.val (.ptr (.blk 1 0)) []) (mcVolMem false) :=
  .memcpyZero noConflict_nil3 rfl (.blk rfl rfl rfl (by decide)) (.blk rfl rfl rfl (by decide)) rfl rfl

/-- `mcMem` with bytes 4 to 16 of the source volatile (an object with a
volatile member after an ordinary one). -/
def mcPartMem : Mem :=
  { mcMem with blocks := fun b => if b = 0 then some (obj16 srcBytes true [(4, 16)]) else (mcMem).blocks b }

/-- **A copy of the ordinary bytes only is not `RedUB.volCopy`**: 4 bytes
from offset 0 of the source, none volatile, to the plain destination. -/
theorem memcpy_ordinary_part_not_volCopy (h : RedUB ctxA (mcR (.blk 1 0) (.blk 0 0) 4) mcPartMem) :
    ∃ m₁, Mem.RevealMore mcPartMem m₁ ∧ ¬ ∃ r' m', Red ctxA (mcR (.blk 1 0) (.blk 0 0) 4) m₁ r' m' := by
  cases h with
  | placed hm _ hn => exact ⟨_, hm, hn⟩
  | picked _ hc => obtain ⟨_, _, _, _, ht, ha, -⟩ := hc; cases ht <;> cases ha
  | nullptrAccess _ hm hn => exact ⟨_, hm, hn⟩
  | bitField hm _ hn => exact ⟨_, hm, hn⟩
  | volBitField ha => cases ha
  | volVa ha => cases ha
  | volAgg ha _ _ hc => cases ha <;> cases hc
  | volObj ha => simp [accessed, mcR] at ha
  | volCopy _ hq hr hb hv =>
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      obtain ⟨-, r, hr', h1, -, -⟩ := (show VolHit _ _ _ from hv) <;> cases hr <;>
      simp [mcPartMem, mcMem, obj16] at hb <;> subst hb <;> simp_all

/-- **A copy of the volatile bytes is**: 4 bytes from offset 4 of the
same source (`RedUB.volCopy` at the offset `Mem.Resolve` gives). -/
theorem memcpy_volatile_part_ub : RedUB ctxA (mcR (.blk 1 0) (.blk 0 4) 4) mcPartMem :=
  .volCopy (q := .blk 0 4) (by decide) (.inr ⟨rfl, rfl⟩) (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl
    (show VolHit _ _ _ from ⟨by decide, (4, 16), List.mem_singleton_self _, by decide, by decide, by decide⟩)

end VerifiedCC.C.SemTestsMemcpy
