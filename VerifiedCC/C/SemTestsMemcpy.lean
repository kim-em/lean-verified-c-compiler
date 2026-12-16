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
  copy's accesses are not in the value's footprint), `memcpy_adjacent_ok`
  (ranges that touch but do not overlap);
* the empty copy: `memcpy_zero_past_ok` (a pointer just past an object),
  `memcpy_zero_null_ub` (a null pointer is undefined also for 0 bytes,
  7.24.1p2);
* undefined copies: `memcpy_overlap_ub`, `memcpy_oob_ub`,
  `memcpy_readonly_ub`, `memcpy_dead_ub`, `memcpy_conflict_ub`;
* the slice: `memcpy_unfolds`, `memcpy_inSlice`, and
  `memcpy_volatile_ok` (an object defined `volatile` is copied as
  ordinary bytes: a deliberate strengthening of C17 6.7.3p6, which makes
  it undefined).
-/

namespace VerifiedCC.C.SemTestsMemcpy

open CFrontend CFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsOverflow

def voidTy : QualType := .mk .void {} none
def voidPtrTy : QualType := .mk (.pointer voidTy) {} none
def cvoidPtrTy : QualType := .mk (.pointer (.mk .void { const := true } none)) {} none
def vvoidPtrTy : QualType := .mk (.pointer (.mk .void { volatile := true } none)) {} none

/-- A pointer operand of type `pt` (only the node matters to the rules). -/
def ptrArg (x : String) (pt : QualType) : Ast.Expr := .mk (.var (.local x)) pt .rvalue default

/-- `__builtin_memcpy(d, s, n)` with `d` and `s` of types `dt` and `st`. -/
def mcN (dt : QualType := voidPtrTy) (st : QualType := cvoidPtrTy) : ExprNode :=
  .builtin .memcpy ⟨[ptrArg "d" dt, ptrArg "s" st, ex (.intConst 0)]⟩

/-- The redex with evaluated operands. -/
def mcR (d s : Ptr) (n : Int) (fd : Footprint := []) (fs : Footprint := []) (node : ExprNode := mcN) : RExpr :=
  .op node voidPtrTy [.val (.ptr d) fd, .val (.ptr s) fs, .val (.int n) []]

/-- The source's bytes: the eight fragments of a pointer to block 2, an
indeterminate byte, then integers. -/
def srcBytes (j : Nat) : AByte := if j < 8 then .frag (.blk 2 0) j else if j = 8 then .undef else .int 7

/-- A live object of 16 bytes holding `bytes`, writable or not. -/
def obj16 (bytes : Nat → AByte) (w : Bool := true) : Block :=
  { size := 16, align := 8, contents := bytes, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object w }

/-- Block 0 the source, block 1 the destination (zeros), block 2 the
object the copied pointer points to. -/
def mcMem (dstW : Bool := true) (dstAlive : Bool := true) : Mem :=
  { blocks := fun b =>
      if b = 0 then some (obj16 srcBytes)
      else if b = 1 then some { obj16 (fun _ => .int 0) dstW with alive := dstAlive }
      else if b = 2 then some (obj16 (fun _ => .int 0))
      else none,
    next := 3, clock := 3 }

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
  · exact .memcpy noConflict_nil3 (.blk rfl rfl rfl (by decide) (aligned_one _ _))
      (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl rfl rfl (.inl (by decide))
  · simp [copied, mcMem, Mem.update, Mem.setBytes, Mem.getBytes, obj16, hj]

/-- Ranges of one object that touch but do not overlap are defined:
`memcpy(p + 8, p, 8)`. -/
theorem memcpy_adjacent_ok :
    ∃ r m', Red ctxA (mcR (.blk 0 8) (.blk 0 0) 8) mcMem r m' :=
  ⟨_, _, .memcpy noConflict_nil3 (.blk rfl rfl rfl (by decide) (aligned_one _ _))
    (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl rfl rfl (.inr (.inr (by decide)))⟩

/-! ### The empty copy -/

/-- Copying 0 bytes to just past an object is defined. -/
theorem memcpy_zero_past_ok :
    ∃ r m', Red ctxA (mcR (.blk 1 16) (.blk 0 0) 0) mcMem r m' :=
  ⟨_, _, .memcpy noConflict_nil3 (.blk rfl rfl rfl (by decide) (aligned_one _ _))
    (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl rfl rfl (.inl (by decide))⟩

/-- Copying 0 bytes to a null pointer is undefined (C17 7.24.1p2): the
redex is in the slice and has no step. -/
theorem memcpy_zero_null_ub :
    RedInSlice T (mcR (.addr 0) (.blk 0 0) 0) ∧ ¬ ∃ r m', Red ctxA (mcR (.addr 0) (.blk 0 0) 0) mcMem r m' := by
  refine ⟨⟨by simp [mcR, RExpr.done], trivial⟩, ?_⟩
  rintro ⟨r, m', h⟩
  cases h with
  | memcpy _ hd => cases hd

/-! ### Undefined copies -/

/-- Overlapping ranges are undefined (7.24.2.1p2): `memcpy(p + 4, p, 8)`. -/
theorem memcpy_overlap_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 0 4) (.blk 0 0) 8) mcMem r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | memcpy _ hd hs _ _ _ hov =>
    cases hd; cases hs
    rcases hov with h | h | h <;> simp at h

/-- A copy past the end of the destination is undefined. -/
theorem memcpy_oob_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 1 1) (.blk 0 0) 16) mcMem r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | memcpy _ hd =>
    cases hd with
    | blk hb _ _ hsz =>
      simp only [mcMem, Mem.norm] at hb
      simp at hb; subst hb
      simp [obj16] at hsz

/-- A copy into an object defined `const` is undefined (6.7.3p6). -/
theorem memcpy_readonly_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 1 0) (.blk 0 0) 4) (mcMem false) r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | memcpy _ hd _ hb hw =>
    cases hd
    simp only [mcMem, Mem.norm] at hb
    simp at hb; subst hb
    simp [obj16, Block.isWritable] at hw

/-- A copy into a dead object is undefined (6.2.4p2). -/
theorem memcpy_dead_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 1 0) (.blk 0 0) 4) (mcMem true false) r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | memcpy _ hd =>
    cases hd with
    | blk hb ha =>
      simp only [mcMem, Mem.norm] at hb
      simp at hb; subst hb
      simp at ha

/-- `__builtin_memcpy(&i, &i, i++)`-like operands whose accesses conflict
are undefined (C17 6.5p2): the operands are unsequenced, as a call's
arguments are. -/
theorem memcpy_conflict_ub (m m' : Mem) (r : RExpr) :
    ¬ Red ctxA (mcR (.blk 1 0) (.blk 0 0) 4 [⟨true, 2, 0, 4, false⟩] [⟨false, 2, 0, 4, false⟩]) m r m' := by
  intro h
  cases h with
  | memcpy hnc =>
    exact hnc 0 1 _ _ (by decide) rfl rfl (by unfold Conflict Touch.Same; decide)

/-! ### The slice -/

/-- The builtin unfolds to its three operands (`builtinKids`). -/
theorem memcpy_unfolds : kidsOf mcN = some [ptrArg "d" voidPtrTy, ptrArg "s" cvoidPtrTy, ex (.intConst 0)] := rfl

/-- The builtin is in the slice (`NodeInSlice`), so a copy with no step
is undefined, not stuck. -/
theorem memcpy_inSlice : NodeInSlice T mcN voidPtrTy := trivial

/-- **Volatile objects are copied as ordinary bytes**: with `d` of type
`volatile void *`, the builtin is in the slice and copies as before. C17
6.7.3p6 makes this undefined (a non-volatile access to an object defined
`volatile`); this semantics defines it, as GCC does, which a refinement
allows. -/
theorem memcpy_volatile_ok :
    NodeInSlice T (mcN vvoidPtrTy) voidPtrTy ∧
      Red ctxA (mcR (.blk 1 0) (.blk 0 0) 16 [] [] (mcN vvoidPtrTy)) mcMem (.val (.ptr (.blk 1 0)) [])
        (copied mcMem 0 0 16) :=
  ⟨trivial, .memcpy noConflict_nil3 (.blk rfl rfl rfl (by decide) (aligned_one _ _))
    (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl rfl rfl (.inl (by decide))⟩

end VerifiedCC.C.SemTestsMemcpy
