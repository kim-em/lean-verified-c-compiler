/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsOverflow
import VerifiedCC.C.VolChecks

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
  `memcpy_zero_src_beyond_ub` (a source beyond just past its object),
  `memcpy_zero_addr_ub` (any address with no provenance, either operand,
  any memory),
  `memcpy_zero_keeps_amb` (an ambiguous pointer valid under both
  candidates keeps both, so a later `p - 1` is defined),
  `memcpy_zero_amb_lo_ok` (one just past a writable object and at the
  start of a read-only one is a valid destination only as the former,
  and that pick is recorded), `memcpy_zero_result` (the value is `d`,
  the operands settled, the memory unchanged),
  `memcpy_zero_readonly_ub` (a `const` destination is an invalid
  argument, 7.1.4p1);
* picks of an empty copy (`Mem.ZeroPick`): `memcpy_zero_amb_hi_commits`
  (the upper candidate only), `memcpy_zero_linked_alias` (the pick
  reaches a linked alias), `memcpy_zero_committed` (an earlier choice is
  kept), `memcpy_zero_same_amb` (`memcpy(p, p, 0)`),
  `memcpy_zero_amb_none_writable`, `memcpy_zero_src_keeps_amb` (a source
  needs no writability), `memcpy_zero_commit_then_free` and
  `memcpy_zero_lo_then_free` (a pick outlives the picked block),
  `memcpy_zero_pick_result` (value and footprint of a step that records a
  pick), `memcpy_zero_pick_conflict_ub` and
  `memcpy_zero_pick_src_count_conflict_ub`, `memcpy_zero_dead_candidates`
  (an unpicked pointer with a dead candidate), `memcpy_zero_pick_step`
  (the pick reaches the next state), `memcpy_zero_fn_src_ub`,
  `memcpy_zero_unlinked_kept`, `memcpy_zero_committed_upper_ro`,
  `memcpy_zero_src_two_ro`, `memcpy_zero_dst_upper_died` and
  `memcpy_zero_same_amb_lo` (`memcpy(p, p, 0)` picking the lower block);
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
  undefined, C17 6.7.3p6, `RedUB.volCopy`), `memcpy_volatile_zero_ok`
  (an empty copy to a volatile object is not `RedUB.volCopy`),
  `memcpy_zero_named_volatile_not_volCopy` (nor one naming a volatile
  object as either operand, which `VolTouch` finds touched) and
  `memcpy_volatile_zero_amb` (an empty copy picks a volatile candidate
  with no volatile access);
* through a pointer to volatile (#1190 (a)): `memcpy_volPtr_plain_defined`
  (from an ordinary object, a defined copy) and `memcpy_volPtr_volatile_ub`
  (from an object defined `volatile`, `RedUB.volCopy`).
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
def srcBytes (j : Nat) : AByte := if j < 8 then .frag (.blk 2 0 .whole) j else if j = 8 then .undef else .int 7

/-- `unsigned char[16]`, `const` unless `w`, `volatile` if `v`: the type
of a 16-byte buffer below. -/
def buf16 (w v : Bool) : DeclTy :=
  fixTy (fxArr (fxQ .uchar { const := !w, volatile := v }) 16)

/-- A live object of 16 bytes holding `bytes`, writable or not, of
declared type `ty` (by default the non-volatile buffer `buf16` whose
`const` matches; its volatile bits are `ty`'s). -/
def obj16 (bytes : Nat → AByte) (w : Bool := true) (ty : DeclTy := buf16 w false) : Block :=
  { size := 16, align := 8, contents := bytes, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object w, owner := .unit, ty }

/-- Block 0 the source, block 1 the destination (zeros), block 2 the
object the copied pointer points to (writable when `upW`). -/
def mcMem (dstW : Bool := true) (dstAlive : Bool := true) (upW : Bool := true) : Mem :=
  { blocks := fun b =>
      if b = 0 then some (obj16 srcBytes)
      else if b = 1 then some { obj16 (fun _ => .int 0) dstW with alive := dstAlive }
      else if b = 2 then some (obj16 (fun _ => .int 0) upW)
      else none,
    next := 3, clock := 3, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem aligned_one (m : Mem) (p : Ptr) : Mem.Aligned m p 1 := fun _ _ => Nat.mod_one _

/-- Operands that make no accesses do not conflict. -/
theorem noConflict_nil3 : NoConflict [[], [], []] := by
  rintro (_ | _ | _ | i) (_ | _ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all

/-- An empty copy's destination pick on a block pointer into a writable
object with no `const` part. -/
theorem zd {m : Mem} {b off blk} (hb : m.blocks b = some blk) (ha : blk.alive = true) (ho : blk.isObject = true)
    (hs : off ≤ blk.size) (hw : blk.isWritable = true) (hc : blk.constFree = true) :
    Mem.ZeroPick m (Mem.ZeroDst m) (.blk b off .whole) b m :=
  .blk ⟨.blk hb ha ho hs, blk, hb, Block.zeroDst_of_constFree hw hc⟩

/-- An empty copy's source pick on a block pointer. -/
theorem zs {m : Mem} {b off blk} (hb : m.blocks b = some blk) (ha : blk.alive = true) (ho : blk.isObject = true)
    (hs : off ≤ blk.size) : Mem.ZeroPick m (Mem.ZeroArg m) (.blk b off .whole) b m :=
  .blk (.blk hb ha ho hs)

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
    Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 16) (mcMem) (.val (.ptr (.blk 1 0 .whole)) []) (copied mcMem 0 0 16) ∧
      ∀ j < 16, ((copied mcMem 0 0 16).blocks 1).map (·.contents j) = some (srcBytes j) := by
  refine ⟨?_, fun j hj => ?_⟩
  · exact .memcpy noConflict_nil3 (by decide) (.blk rfl rfl rfl (by decide) (aligned_one _ _))
      (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl (by writable_bytes) rfl (.inl (by decide))
  · simp [copied, mcMem, Mem.update, Mem.setBytes, Mem.getBytes, obj16, hj]

/-- A partial copy at unequal offsets, `memcpy(d + 3, s + 6, 4)`: the
destination's bytes 3 to 6 are the source's bytes 6 to 9 (two pointer
fragments, the indeterminate byte, an integer), and its other bytes are
unchanged. -/
theorem memcpy_partial :
    Red ctxA (mcR (.blk 1 3 .whole) (.blk 0 6 .whole) 4) (mcMem) (.val (.ptr (.blk 1 3 .whole)) []) (copied mcMem 3 6 4) ∧
      ((copied mcMem 3 6 4).blocks 1).map (fun blk => (List.range 16).map blk.contents) =
        some [.int 0, .int 0, .int 0, .frag (.blk 2 0 .whole) 6, .frag (.blk 2 0 .whole) 7, .undef, .int 7,
          .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0] := by
  refine ⟨?_, ?_⟩
  · exact .memcpy noConflict_nil3 (by decide) (.blk rfl rfl rfl (by decide) (aligned_one _ _))
      (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl (by writable_bytes) rfl (.inl (by decide))
  · simp [copied, mcMem, Mem.update, Mem.setBytes, Mem.getBytes, obj16, srcBytes, List.range, List.range.loop]

/-- Ranges of one object that touch but do not overlap are defined, the
destination above the source, `memcpy(p + 8, p, 8)`, and below it,
`memcpy(p, p + 8, 8)`. -/
theorem memcpy_adjacent_ok :
    (∃ r m', Red ctxA (mcR (.blk 0 8 .whole) (.blk 0 0 .whole) 8) mcMem r m') ∧
      ∃ r m', Red ctxA (mcR (.blk 0 0 .whole) (.blk 0 8 .whole) 8) mcMem r m' :=
  ⟨⟨_, _, .memcpy noConflict_nil3 (by decide) (.blk rfl rfl rfl (by decide) (aligned_one _ _))
    (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl (by writable_bytes) rfl (.inr (.inr (by decide)))⟩,
   ⟨_, _, .memcpy noConflict_nil3 (by decide) (.blk rfl rfl rfl (by decide) (aligned_one _ _))
    (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl (by writable_bytes) rfl (.inr (.inl (by decide)))⟩⟩

/-- A write in the count, `memcpy(d, s, i++)` (`i` in block 3), does not
conflict with the pointers, and is settled when the builtin returns. -/
theorem memcpy_count_settled :
    Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 4 [] [] mcN [⟨true, 3, 0, 4, false, false, false, .plain⟩]) mcMem
      (.val (.ptr (.blk 1 0 .whole)) [⟨true, 3, 0, 4, true, true, false, .plain⟩]) (copied mcMem 0 0 4) := by
  refine .memcpy ?_ (by decide) (.blk rfl rfl rfl (by decide) (aligned_one _ _))
    (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl (by writable_bytes) rfl (.inl (by decide))
  rintro (_ | _ | _ | i) (_ | _ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all

/-! ### The empty copy -/

/-- Copying 0 bytes to just past an object is defined. -/
theorem memcpy_zero_past_ok :
    ∃ r m', Red ctxA (mcR (.blk 1 16 .whole) (.blk 0 0 .whole) 0) mcMem r m' :=
  ⟨_, _, .memcpyZero noConflict_nil3 rfl (zd rfl rfl rfl (by decide) rfl (by decide +kernel)) (zs rfl rfl rfl (by decide))⟩

/-- Copying 0 bytes to a pointer beyond just past an object is undefined
(7.24.1p2). -/
theorem memcpy_zero_beyond_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 1 17 .whole) (.blk 0 0 .whole) 0) mcMem r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd =>
    cases hd with
    | blk hd =>
      obtain ⟨hd, -⟩ := hd
      cases hd with
      | blk hb _ _ hs =>
        simp only [mcMem] at hb
        simp at hb; subst hb
        simp [obj16] at hs

/-- The same for the source: copying 0 bytes from just past an object is
defined under the model's reading (C17 7.24.1p2 asks a valid pointer,
6.5.6p8 lets this one be formed), from a pointer further on undefined. -/
theorem memcpy_zero_src_beyond_ub :
    (∃ r m', Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 16 .whole) 0) mcMem r m') ∧
      ¬ ∃ r m', Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 17 .whole) 0) mcMem r m' := by
  refine ⟨⟨_, _, .memcpyZero noConflict_nil3 rfl (zd rfl rfl rfl (by decide) rfl (by decide +kernel)) (zs rfl rfl rfl (by decide))⟩,
    fun ⟨r, m', h⟩ => ?_⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd hs =>
    cases hd
    cases hs with
    | blk hs =>
      cases hs with
      | blk hb _ _ hs =>
        simp only [mcMem] at hb
        simp at hb; subst hb
        simp [obj16] at hs

/-- Copying 0 bytes to a null pointer is undefined (C17 7.24.1p2): the
redex is in the slice and has no step. -/
theorem memcpy_zero_null_ub :
    RedInSlice T #[] (mcR (.addr 0) (.blk 0 0 .whole) 0) ∧ ¬ ∃ r m', Red ctxA (mcR (.addr 0) (.blk 0 0 .whole) 0) mcMem r m' := by
  refine ⟨⟨by simp [RExpr.done], trivial⟩, ?_⟩
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ _ hd => cases hd
  | memcpyZero _ _ hd => cases hd

/-- Copying 0 bytes from a null pointer, to a valid destination, is
undefined too (7.24.1p2). -/
theorem memcpy_zero_null_src_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 1 0 .whole) (.addr 0) 0) mcMem r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ _ hs => cases hs

/-- **An address with no provenance is no valid argument** (C17
6.3.2.3p5, 7.24.1p2; TS 6010: a cast with no exposed object there gives
`.addr a`, `Mem.IntToPtr.none`), for every `a`, as the destination or
as the source, whatever the other operand, in every memory: even one
whose exposed object now lies at `a`, as for a pointer cast before the
object was exposed (`Mem.norm` gives `.addr a` back, and the empty
copy's check recovers no provenance from the address; a fresh cast of
`a` could, `Mem.IntToPtr`). -/
theorem memcpy_zero_addr_ub (m : Mem) (a : Nat) (q : Ptr) (fd fs fn : Footprint) :
    (¬ ∃ r m', Red ctxA (mcR (.addr a) q 0 fd fs mcN fn) m r m') ∧
      ¬ ∃ r m', Red ctxA (mcR q (.addr a) 0 fd fs mcN fn) m r m' := by
  refine ⟨fun ⟨r, m', h⟩ => ?_, fun ⟨r, m', h⟩ => ?_⟩
  · cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | memcpy _ hn => simp at hn
    | memcpyZero _ _ hd => cases hd
  · cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | memcpy _ hn => simp at hn
    | memcpyZero _ _ _ hs => cases hs

/-- An empty copy, `memcpy(d, s, i++)` with `n` 0: its value is `d`, the
count's write is settled on return, and the memory is unchanged. -/
theorem memcpy_zero_result :
    (∃ r m', Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 0 [] [] mcN [⟨true, 3, 0, 4, false, false, false, .plain⟩]) mcMem r m') ∧
      ∀ r m', Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 0 [] [] mcN [⟨true, 3, 0, 4, false, false, false, .plain⟩]) mcMem r m' →
        r = .val (.ptr (.blk 1 0 .whole)) [⟨true, 3, 0, 4, true, true, false, .plain⟩] ∧ m' = mcMem := by
  refine ⟨⟨_, _, .memcpyZero ?_ rfl (zd rfl rfl rfl (by decide) rfl (by decide +kernel)) (zs rfl rfl rfl (by decide))⟩,
    fun r m' h => ?_⟩
  · rintro (_ | _ | _ | i) (_ | _ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all
  · cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | memcpy _ hn => simp at hn
    | memcpyZero _ _ hd hs => cases hd; cases hs; exact ⟨rfl, rfl⟩

/-- **An empty copy valid under both candidates picks no block.** `p`,
ambiguous between the end of block 1 and the start of block 2 (installed
directly: `mcMem` is a synthetic fixture standing for an
integer-to-pointer cast at their common address), both writable, is valid
for `memcpy(p, s, 0)` under either, and the copy leaves it ambiguous:
whatever step the copy takes, the memory is unchanged, and `p - 1`, one
byte back, is then defined (into block 1), as it is without the copy. -/
theorem memcpy_zero_keeps_amb :
    (∃ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) mcMem r m') ∧
      ∀ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) mcMem r m' →
        m' = mcMem ∧ Mem.PtrAdd m' (m'.norm (.amb 1 2 0 .whole)) (-1) (.blk 1 15 .whole) := by
  have hn : mcMem.norm (.amb 1 2 0 .whole) = .amb 1 2 0 .whole := by simp [Mem.norm, Mem.choiceOf, mcMem, Mem.aliveB, obj16]
  refine ⟨⟨_, _, .memcpyZero noConflict_nil3 rfl
    (by rw [hn]; exact .both (b := 2) ⟨.ambLo rfl rfl rfl, _, rfl, (by zero_dst)⟩ ⟨.ambHi rfl rfl rfl, _, rfl, (by zero_dst)⟩ (.inr rfl))
    (zs rfl rfl rfl (by decide))⟩, fun r m' h => ?_⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd hs =>
    rw [hn] at hd
    cases hd with
    | both =>
      cases hs with
      | blk =>
        refine ⟨rfl, ?_⟩
        show Mem.PtrAdd mcMem (.amb 1 2 0 .whole) (-1) (.blk 1 15 .whole)
        exact .ambDown (blk := { obj16 (fun _ => .int 0) true with alive := true }) rfl rfl (by decide) (by decide)
    | lo _ h => exact absurd ⟨.ambHi rfl rfl rfl, _, rfl, (by zero_dst)⟩ h
    | hi h _ => exact absurd ⟨.ambLo rfl rfl rfl, _, rfl, (by zero_dst)⟩ h

/-- **An empty copy valid under only the lower candidate picks it.** `p`,
ambiguous between the end of block 1 (writable) and the start of block 2
(read-only), is a valid destination for `memcpy(p, s, 0)` only as just
past block 1, so this use tells the candidates apart (TS 6010 user
disambiguation): every step records the lower choice, after which `p`
is one past block 1. -/
theorem memcpy_zero_amb_lo_ok :
    (∃ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) (mcMem true true false) r m') ∧
      ∀ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) (mcMem true true false) r m' →
        m' = (mcMem true true false).commit (.amb 1 2 0 .whole) false ∧ m'.norm (.amb 1 2 0 .whole) = .blk 1 16 .whole := by
  have hn : (mcMem true true false).norm (.amb 1 2 0 .whole) = .amb 1 2 0 .whole := by
    simp [Mem.norm, Mem.choiceOf, mcMem, Mem.aliveB, obj16]
  have hno : ¬ Mem.ZeroDst (mcMem true true false) (.amb 1 2 0 .whole) 2 := fun ⟨_, _, hb, hw⟩ => by
    simp [mcMem] at hb; subst hb; simp [obj16, Block.isWritable] at hw
  refine ⟨⟨_, _, .memcpyZero noConflict_nil3 rfl
    (by rw [hn]; exact .lo ⟨.ambLo rfl rfl rfl, _, rfl, (by zero_dst)⟩ hno)
    (zs rfl rfl rfl (by decide))⟩, fun r m' h => ?_⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd hs =>
    rw [hn] at hd
    cases hd with
    | both _ h₂ => exact absurd h₂ hno
    | lo => cases hs with
      | blk => exact ⟨rfl, by simp [Mem.norm, Mem.commit, Mem.choiceOf, mcMem, Mem.blockSize, obj16]⟩
    | hi h _ => exact absurd ⟨.ambLo rfl rfl rfl, _, rfl, (by zero_dst)⟩ h

/-- Copying 0 bytes into an object defined `const` is undefined: a
pointer to storage that cannot be modified is an invalid argument for the
destination (C17 7.1.4p1), even when nothing is written. -/
theorem memcpy_zero_readonly_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 0) (mcMem false) r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd =>
    cases hd with
    | blk hd =>
      obtain ⟨-, _, hb, hw⟩ := hd
      simp only [mcMem] at hb
      simp at hb; subst hb
      simp [obj16, Block.isWritable] at hw

/-! ### Picks of an empty copy (`Mem.ZeroPick`) -/

/-- Block 1 read-only, block 2 writable: `.amb 1 2 0 .whole` is a valid
destination only at the start of block 2. -/
abbrev mcHi : Mem := mcMem false

theorem mcHi_norm : mcHi.norm (.amb 1 2 0 .whole) = .amb 1 2 0 .whole := by
  simp [Mem.norm, Mem.choiceOf, mcMem, Mem.aliveB, obj16]

theorem mcHi_lo_bad (m : Mem) (hm : m.blocks = mcHi.blocks) (p : Ptr) : ¬ Mem.ZeroDst m p 1 :=
  fun ⟨_, _, hb, hw⟩ => by rw [hm] at hb; simp [mcMem] at hb; subst hb; simp [obj16, Block.isWritable] at hw

theorem mcHi_hi_ok : Mem.ZeroDst mcHi (.amb 1 2 0 .whole) 2 := ⟨.ambHi rfl rfl rfl, _, rfl, (by zero_dst)⟩

/-- **An empty copy valid under only the upper candidate picks it**, in
every step: `p`, ambiguous between the end of the read-only block 1 and
the start of the writable block 2, is a valid destination only as the
start of block 2 (the model judges the candidate just past block 1 by
block 1's writability, `Mem.ZeroDst`; C17 7.1.4p1 and 7.24.1p2 give the
requirement on the argument), so the use tells them apart (TS 6010 user
disambiguation): the choice is recorded, `p` is then `&b2[0]`, and
`p - 1` has no step (6.5.6p8). -/
theorem memcpy_zero_amb_hi_commits :
    (∃ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) mcHi r m') ∧
      ∀ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) mcHi r m' →
        m' = mcHi.commit (.amb 1 2 0 .whole) true ∧ m'.norm (.amb 1 2 0 .whole) = .blk 2 0 .whole ∧
          ∀ q, ¬ Mem.PtrAdd m' (m'.norm (.amb 1 2 0 .whole)) (-1) q := by
  refine ⟨⟨_, _, .memcpyZero noConflict_nil3 rfl
    (by rw [mcHi_norm]; exact .hi (mcHi_lo_bad mcHi rfl _) mcHi_hi_ok) (zs rfl rfl rfl (by decide))⟩,
    fun r m' h => ?_⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd hs =>
    rw [mcHi_norm] at hd
    cases hd with
    | both h₁ => exact absurd h₁ (mcHi_lo_bad mcHi rfl _)
    | lo h₁ => exact absurd h₁ (mcHi_lo_bad mcHi rfl _)
    | hi =>
      cases hs with
      | blk =>
        have hn : (mcHi.commit (.amb 1 2 0 .whole) true).norm (.amb 1 2 0 .whole) = .blk 2 0 .whole := by
          simp [Mem.norm, Mem.commit, Mem.choiceOf, mcMem]
        refine ⟨rfl, hn, fun q hp => ?_⟩
        rw [hn] at hp
        cases hp with
        | blk _ _ _ _ h0 => exact absurd h0 (by decide)

/-- `mcHi` with identifiers 0 and 1 one class (representative 0),
installed directly (a synthetic fixture), as a relation of the two at
the boundary would link them (`Mem.link`). -/
abbrev mcLinked : Mem := { mcHi with ambRep := fun k => if k = 1 then 0 else k }

/-- **The pick reaches a linked alias**: the empty copy through
`.amb 1 2 1 .whole` records the upper choice for the class, so the alias
`.amb 1 2 0 .whole` then normalises to `&b2[0]` too. The choice is recorded
under the representative (`Mem.commit`), so this fails if it were keyed
on the identifier itself. -/
theorem memcpy_zero_linked_alias :
    (∃ r m', Red ctxA (mcR (.amb 1 2 1 .whole) (.blk 0 0 .whole) 0) mcLinked r m') ∧
      ∀ r m', Red ctxA (mcR (.amb 1 2 1 .whole) (.blk 0 0 .whole) 0) mcLinked r m' →
        m'.norm (.amb 1 2 0 .whole) = .blk 2 0 .whole ∧ m'.norm (.amb 1 2 1 .whole) = .blk 2 0 .whole := by
  have hn : mcLinked.norm (.amb 1 2 1 .whole) = .amb 1 2 1 .whole := by
    simp [Mem.norm, Mem.choiceOf, mcMem, Mem.aliveB, obj16]
  refine ⟨⟨_, _, .memcpyZero noConflict_nil3 rfl
    (by rw [hn]; exact .hi (mcHi_lo_bad mcLinked rfl _) ⟨.ambHi rfl rfl rfl, _, rfl, (by zero_dst)⟩)
    (zs rfl rfl rfl (by decide))⟩, fun r m' h => ?_⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd hs =>
    rw [hn] at hd
    cases hd with
    | both h₁ => exact absurd h₁ (mcHi_lo_bad mcLinked rfl _)
    | lo h₁ => exact absurd h₁ (mcHi_lo_bad mcLinked rfl _)
    | hi =>
      cases hs with
      | blk => exact ⟨by simp [Mem.norm, Mem.commit, Mem.choiceOf, mcMem],
          by simp [Mem.norm, Mem.commit, Mem.choiceOf, mcMem]⟩

/-- `mcHi` with identifier 0's choice already recorded, `s` (an earlier
use picked a block). -/
abbrev mcChosen (s : Bool) : Mem := { mcHi with ambChoice := fun k => if k = 0 then some s else none }

/-- **An ambiguity already committed is a block pointer to the copy**:
committed to the upper block, `Mem.norm` gives `&b2[0]` and the copy
takes it as it is (`ZeroPick.blk`), in every step leaving the memory as
it was; committed to the read-only lower block, `p` is one past block 1,
an invalid destination, and the copy has no step (the earlier choice is
not revisited). -/
theorem memcpy_zero_committed :
    (∃ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) (mcChosen true) r m') ∧
      (∀ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) (mcChosen true) r m' → m' = mcChosen true) ∧
      ¬ ∃ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) (mcChosen false) r m' := by
  have hT : (mcChosen true).norm (.amb 1 2 0 .whole) = .blk 2 0 .whole := by simp [Mem.norm, Mem.choiceOf, mcMem]
  have hF : (mcChosen false).norm (.amb 1 2 0 .whole) = .blk 1 16 .whole := by
    simp [Mem.norm, Mem.choiceOf, Mem.blockSize, mcMem, obj16]
  refine ⟨⟨_, _, .memcpyZero noConflict_nil3 rfl (by rw [hT]; exact zd rfl rfl rfl (by decide) rfl (by decide +kernel))
    (zs rfl rfl rfl (by decide))⟩, fun r m' h => ?_, fun ⟨r, m', h⟩ => ?_⟩
  · cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | memcpy _ hn => simp at hn
    | memcpyZero _ _ hd hs => rw [hT] at hd; cases hd; cases hs; rfl
  · cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | memcpy _ hn => simp at hn
    | memcpyZero _ _ hd => rw [hF] at hd; cases hd with
      | blk h₁ => exact mcHi_lo_bad (mcChosen false) rfl _ h₁

/-- **`memcpy(p, p, 0)` with one ambiguous `p`**: the destination's pick
(the upper block, the only writable one) is recorded first, and the
rule's premises normalise the source in the memory after it
(`Red.memcpyZero`); the theorem shows that the copy steps and that every
step records exactly the upper choice. -/
theorem memcpy_zero_same_amb :
    (∃ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.amb 1 2 0 .whole) 0) mcHi r m') ∧
      ∀ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.amb 1 2 0 .whole) 0) mcHi r m' → m' = mcHi.commit (.amb 1 2 0 .whole) true := by
  have h1 : (mcHi.commit (.amb 1 2 0 .whole) true).norm (.amb 1 2 0 .whole) = .blk 2 0 .whole := by
    simp [Mem.norm, Mem.commit, Mem.choiceOf, mcMem]
  refine ⟨⟨_, _, .memcpyZero noConflict_nil3 rfl
    (by rw [mcHi_norm]; exact .hi (mcHi_lo_bad mcHi rfl _) mcHi_hi_ok)
    (by rw [h1]; exact zs rfl rfl rfl (by decide))⟩, fun r m' h => ?_⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd hs =>
    rw [mcHi_norm] at hd
    cases hd with
    | both h₁ => exact absurd h₁ (mcHi_lo_bad mcHi rfl _)
    | lo h₁ => exact absurd h₁ (mcHi_lo_bad mcHi rfl _)
    | hi => rw [h1] at hs; cases hs; rfl

/-- **Neither candidate writable**: with both blocks read-only, `p` is no
valid destination under either interpretation, and the copy has no step:
as the start of block 2 it points to storage that cannot be modified
(C17 7.1.4p1), and as one past block 1 it is judged by block 1's
writability, the model's reading (`Mem.ZeroDst`). -/
theorem memcpy_zero_amb_none_writable :
    ¬ ∃ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) (mcMem false true false) r m' := by
  rintro ⟨r, m', h⟩
  have hn : (mcMem false true false).norm (.amb 1 2 0 .whole) = .amb 1 2 0 .whole := by
    simp [Mem.norm, Mem.choiceOf, mcMem, Mem.aliveB, obj16]
  have bad : ∀ b, ¬ Mem.ZeroDst (mcMem false true false) (.amb 1 2 0 .whole) b := fun b ⟨ha, _, hb, hw⟩ => by
    cases ha <;> (simp [mcMem] at hb; subst hb; simp [obj16, Block.isWritable] at hw)
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd =>
    rw [hn] at hd
    cases hd with
    | both h₁ => exact bad _ h₁
    | lo h₁ => exact bad _ h₁
    | hi _ h₂ => exact bad _ h₂

/-- **A source needs no writability**: with an independent writable
destination `&b0[0]`, an ambiguous source `p` between the end of the
read-only block 1 and the start of the writable block 2 is valid under
both candidates (`Mem.ZeroArg`), so every step keeps it ambiguous; and a
source whose candidates are both read-only is valid too (C17 7.24.2.1p1,
the source a `const void *`; 7.24.1p2). -/
theorem memcpy_zero_src_keeps_amb :
    (∃ r m', Red ctxA (mcR (.blk 0 0 .whole) (.amb 1 2 0 .whole) 0) mcHi r m') ∧
      (∀ r m', Red ctxA (mcR (.blk 0 0 .whole) (.amb 1 2 0 .whole) 0) mcHi r m' →
        m' = mcHi ∧ m'.norm (.amb 1 2 0 .whole) = .amb 1 2 0 .whole) ∧
      ∃ r m', Red ctxA (mcR (.blk 0 0 .whole) (.amb 1 2 0 .whole) 0) (mcMem false true false) r m' := by
  have hn2 : (mcMem false true false).norm (.amb 1 2 0 .whole) = .amb 1 2 0 .whole := by
    simp [Mem.norm, Mem.choiceOf, mcMem, Mem.aliveB, obj16]
  refine ⟨⟨_, _, .memcpyZero noConflict_nil3 rfl (zd rfl rfl rfl (by decide) rfl (by decide +kernel))
    (by rw [mcHi_norm]; exact .both (b := 1) (.ambLo rfl rfl rfl) (.ambHi rfl rfl rfl) (.inl rfl))⟩,
    fun r m' h => ?_,
    ⟨_, _, .memcpyZero noConflict_nil3 rfl (zd rfl rfl rfl (by decide) rfl (by decide +kernel))
      (by rw [hn2]; exact .both (b := 1) (.ambLo rfl rfl rfl) (.ambHi rfl rfl rfl) (.inl rfl))⟩⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd hs =>
    cases hd
    rw [mcHi_norm] at hs
    cases hs with
    | both => exact ⟨rfl, mcHi_norm⟩
    | lo _ h => exact absurd (.ambHi rfl rfl rfl) h
    | hi h _ => exact absurd (.ambLo rfl rfl rfl) h

/-- The upper block of `mcHi`. -/
def blk2 : Block := obj16 (fun _ => .int 0) true

/-- **A recorded pick outlives the picked block**: after an empty copy
records the upper choice for `p` (`memcpy_zero_amb_hi_commits`) and block
2 is freed, `p` is `&b2[0]` of a dead block, so a later empty copy from
it has no step (C17 6.2.4p2, 7.24.1p2), although block 1 is still live;
without the recorded choice, `p` with only block 1 live is just past
block 1, a valid source. -/
theorem memcpy_zero_commit_then_free :
    (¬ ∃ r m', Red ctxA (mcR (.blk 0 0 .whole) (.amb 1 2 0 .whole) 0) ((mcHi.commit (.amb 1 2 0 .whole) true).free 2 blk2) r m') ∧
      ∃ r m', Red ctxA (mcR (.blk 0 0 .whole) (.amb 1 2 0 .whole) 0) (mcHi.free 2 blk2) r m' := by
  have hT : ((mcHi.commit (.amb 1 2 0 .whole) true).free 2 blk2).norm (.amb 1 2 0 .whole) = .blk 2 0 .whole := by
    simp [Mem.norm, Mem.commit, Mem.free, Mem.update, Mem.choiceOf, mcMem]
  have hF : (mcHi.free 2 blk2).norm (.amb 1 2 0 .whole) = .blk 1 16 .whole := by
    simp [Mem.norm, Mem.free, Mem.update, Mem.choiceOf, Mem.aliveB, Mem.blockSize, mcMem, blk2, obj16]
  refine ⟨fun ⟨r, m', h⟩ => ?_, ⟨_, _, .memcpyZero noConflict_nil3 rfl
    (zd (by simp [Mem.free, Mem.update, mcMem]; rfl) rfl rfl (by decide) rfl (by decide +kernel))
    (by rw [hF]; exact .blk (.blk (by simp [Mem.free, Mem.update, mcMem]; rfl) rfl rfl (by decide)))⟩⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd hs =>
    cases hd
    rw [hT] at hs
    cases hs with
    | blk h =>
      cases h with
      | blk hb ha =>
        simp [Mem.free, Mem.update, Mem.commit, Mem.choiceOf, mcMem] at hb
        subst hb; simp at ha

/-- Synthetic reads (of a block 3 that the fixtures do not hold: the
redex is given its footprints directly) made by the pointer operands
and the count of a call, and a write `wrD` to what `rdD` reads. -/
def rdD : Touch := ⟨false, 3, 0, 4, false, false, false, .plain⟩
def rdS : Touch := ⟨false, 3, 4, 4, false, false, false, .plain⟩
def rdN : Touch := ⟨false, 3, 8, 4, false, false, false, .plain⟩
def wrD : Touch := ⟨true, 3, 0, 4, false, false, false, .plain⟩

/-- **A step that records a pick returns `d` with the operands settled**:
`memcpy(p, s, 0)` with `p` the ambiguity of `memcpy_zero_amb_hi_commits`,
a distinct source `&b0[0]`, and reads in both pointer operands and the
count: every step's value is `p` itself, with the three reads, in order,
settled by the call (C17 7.24.2.1p3, 6.5.2.2p10), and its memory records
the upper choice. -/
theorem memcpy_zero_pick_result :
    (∃ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0 [rdD] [rdS] mcN [rdN]) mcHi r m') ∧
      ∀ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0 [rdD] [rdS] mcN [rdN]) mcHi r m' →
        r = .val (.ptr (.amb 1 2 0 .whole))
          [{ rdD with settled := true, byCall := true }, { rdS with settled := true, byCall := true },
            { rdN with settled := true, byCall := true }] ∧
        m' = mcHi.commit (.amb 1 2 0 .whole) true := by
  have hnc : NoConflict [[rdD], [rdS], [rdN]] := by
    have hr : ∀ (k : Nat) (f : Footprint), [[rdD], [rdS], [rdN]][k]? = some f →
        ∀ t : Touch, t ∈ f → t.write = false := by
      rintro (_ | _ | _ | k) f h t ht <;> simp at h <;> subst h <;> simp at ht <;> subst ht <;> rfl
    rintro i j f g - hi hj ⟨x, hx, y, hy, -, hw⟩
    rw [hr _ _ hi x hx, hr _ _ hj y hy] at hw
    simp at hw
  refine ⟨⟨_, _, .memcpyZero hnc rfl
    (by rw [mcHi_norm]; exact .hi (mcHi_lo_bad mcHi rfl _) mcHi_hi_ok) (zs rfl rfl rfl (by decide))⟩,
    fun r m' h => ?_⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd hs =>
    rw [mcHi_norm] at hd
    cases hd with
    | both h₁ => exact absurd h₁ (mcHi_lo_bad mcHi rfl _)
    | lo h₁ => exact absurd h₁ (mcHi_lo_bad mcHi rfl _)
    | hi => cases hs; exact ⟨rfl, rfl⟩

/-- **Conflicting operands are undefined on a copy that would pick**:
the destination operand writes the object the source operand reads,
unsequenced (C17 6.5p2), so `memcpy(p, s, 0)` with `p` the ambiguity
of `memcpy_zero_amb_hi_commits` has no step. -/
theorem memcpy_zero_pick_conflict_ub :
    ¬ ∃ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0 [wrD] [rdD]) mcHi r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero hnc =>
    exact hnc 0 1 _ _ (by decide) rfl rfl
      ⟨wrD, List.mem_singleton_self _, rdD, List.mem_singleton_self _, ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, Iff.rfl⟩⟩, .inl rfl⟩

/-- The same for the source and the count: `memcpy(p, s + i, i++)`, the
source reading `i` and the count writing it, has no step either (C17
6.5p2), with `p` the ambiguity of `memcpy_zero_amb_hi_commits`. -/
theorem memcpy_zero_pick_src_count_conflict_ub :
    ¬ ∃ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0 [] [rdD] mcN [wrD]) mcHi r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero hnc =>
    exact hnc 2 1 _ _ (by decide) rfl rfl
      ⟨wrD, List.mem_singleton_self _, rdD, List.mem_singleton_self _, ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, Iff.rfl⟩⟩, .inl rfl⟩

/-- **A recorded lower pick outlives its block too, and an unrecorded
pointer falls back as a destination**: with block 2 read-only, the
lower choice recorded (`memcpy_zero_amb_lo_ok`) and block 1 then freed,
`p` is one past a dead block, so an empty copy from it has no step
although block 2 is live; and with both blocks writable and block 2
freed before any pick, `p` normalises to just past the live block 1, a
valid destination, and every step leaves the memory as it is
(C17 6.2.4p2, 7.24.1p2). -/
theorem memcpy_zero_lo_then_free :
    (¬ ∃ r m', Red ctxA (mcR (.blk 0 0 .whole) (.amb 1 2 0 .whole) 0)
        (((mcMem true true false).commit (.amb 1 2 0 .whole) false).free 1 blk2) r m') ∧
      (∃ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) (mcMem.free 2 blk2) r m') ∧
      ∀ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) (mcMem.free 2 blk2) r m' → m' = mcMem.free 2 blk2 := by
  have hF : (((mcMem true true false).commit (.amb 1 2 0 .whole) false).free 1 blk2).norm (.amb 1 2 0 .whole) = .blk 1 16 .whole := by
    simp [Mem.norm, Mem.commit, Mem.free, Mem.update, Mem.choiceOf, Mem.blockSize, mcMem, blk2, obj16]
  have hD : (mcMem.free 2 blk2).norm (.amb 1 2 0 .whole) = .blk 1 16 .whole := by
    simp [Mem.norm, Mem.free, Mem.update, Mem.choiceOf, Mem.aliveB, Mem.blockSize, mcMem, blk2, obj16]
  refine ⟨fun ⟨r, m', h⟩ => ?_, ⟨_, _, .memcpyZero noConflict_nil3 rfl
    (by rw [hD]; exact zd (by simp [Mem.free, Mem.update, mcMem]; rfl) rfl rfl (by decide) rfl (by decide +kernel))
    (zs (by simp [Mem.free, Mem.update, mcMem]; rfl) rfl rfl (by decide))⟩, fun r m' h => ?_⟩
  · cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | memcpy _ hn => simp at hn
    | memcpyZero _ _ hd hs =>
      cases hd
      rw [hF] at hs
      cases hs with
      | blk h =>
        cases h with
        | blk hb ha =>
          simp [Mem.free, Mem.update, Mem.commit, Mem.choiceOf, mcMem] at hb
          subst hb; simp at ha
  · cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | memcpy _ hn => simp at hn
    | memcpyZero _ _ hd hs => rw [hD] at hd; cases hd; cases hs; rfl

/-- **Unpicked, with the lower block dead or both dead**: with block 1
freed and block 2 writable, `p` normalises to `&b2[0]`, a valid
destination, and every step leaves the memory (choices included) as it
is; with both freed, `p` is one past the dead block 1, invalid as the
destination and as the source (C17 6.2.4p2, 7.24.1p2). -/
theorem memcpy_zero_dead_candidates :
    (∃ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) (mcMem.free 1 blk2) r m') ∧
      (∀ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) (mcMem.free 1 blk2) r m' → m' = mcMem.free 1 blk2) ∧
      (¬ ∃ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) ((mcMem.free 1 blk2).free 2 blk2) r m') ∧
      ¬ ∃ r m', Red ctxA (mcR (.blk 0 0 .whole) (.amb 1 2 0 .whole) 0) ((mcMem.free 1 blk2).free 2 blk2) r m' := by
  have hL : (mcMem.free 1 blk2).norm (.amb 1 2 0 .whole) = .blk 2 0 .whole := by
    simp [Mem.norm, Mem.free, Mem.update, Mem.choiceOf, Mem.aliveB, mcMem, blk2, obj16]
  have hB : ((mcMem.free 1 blk2).free 2 blk2).norm (.amb 1 2 0 .whole) = .blk 1 16 .whole := by
    simp [Mem.norm, Mem.free, Mem.update, Mem.choiceOf, Mem.aliveB, Mem.blockSize, mcMem, blk2, obj16]
  have dead : ∀ q b, ¬ Mem.ZeroArg ((mcMem.free 1 blk2).free 2 blk2) (.blk 1 q .whole) b := fun q b h => by
    cases h with
    | blk hb ha => simp [Mem.free, Mem.update, mcMem] at hb; subst hb; simp at ha
  refine ⟨⟨_, _, .memcpyZero noConflict_nil3 rfl
    (by rw [hL]; exact zd (by simp [Mem.free, Mem.update, mcMem]; rfl) rfl rfl (by decide) rfl (by decide +kernel))
    (zs (by simp [Mem.free, Mem.update, mcMem]; rfl) rfl rfl (by decide))⟩,
    fun r m' h => ?_, fun ⟨r, m', h⟩ => ?_, fun ⟨r, m', h⟩ => ?_⟩
  · cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | memcpy _ hn => simp at hn
    | memcpyZero _ _ hd hs => rw [hL] at hd; cases hd; cases hs; rfl
  · cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | memcpy _ hn => simp at hn
    | memcpyZero _ _ hd => rw [hB] at hd; cases hd with | blk h => exact dead _ _ h.1
  · cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | memcpy _ hn => simp at hn
    | memcpyZero _ _ hd hs => cases hd; rw [hB] at hs; cases hs with | blk h => exact dead _ _ h

/-- **The recorded pick reaches the next state** (`Step.exprStep`, which
carries the redex's memory): the empty copy of
`memcpy_zero_amb_hi_commits` as a whole expression steps to its value
in the memory with the upper choice recorded, so a later use of `p` in
that state is `&b2[0]` (`p - 1` has no step there,
`memcpy_zero_amb_hi_commits`). -/
theorem memcpy_zero_pick_step (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step L2 E log (.expr (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) c k actA stk mcHi) none
      (.expr (.val (.ptr (.amb 1 2 0 .whole)) []) c k actA stk (mcHi.commit (.amb 1 2 0 .whole) true)) ∧
      (mcHi.commit (.amb 1 2 0 .whole) true).norm (.amb 1 2 0 .whole) = .blk 2 0 .whole := by
  refine ⟨.exprStep ?_ (by unfold PlugRed; split; exact .here; exact .here)
    (.memcpyZero noConflict_nil3 rfl (by rw [mcHi_norm]; exact .hi (mcHi_lo_bad mcHi rfl _) mcHi_hi_ok)
      (zs (m := mcHi.commit (.amb 1 2 0 .whole) true) (blk := obj16 srcBytes) (off := 0) rfl rfl rfl (by decide))),
    by simp [Mem.norm, Mem.commit, Mem.choiceOf, mcMem]⟩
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

/-- `mcMem` with a live function block 3 (size 1, an environment
function `f`). -/
def mcFn : Mem :=
  { mcMem with
    blocks := fun b => if b = 3 then some { obj16 (fun _ => .undef) with size := 1, kind := .function none "f", ty := .untyped }
      else mcMem.blocks b,
    next := 4 }

/-- **A function block is no valid source**: a synthetic redex (C17
6.5.2.2p2 forbids passing a function designator to the `const void *`
parameter) whose evaluated source is `.blk 3 0 .whole`, a live block with
provenance and in bounds that is a function, not an object, has no step:
the object-kind guard of `Mem.ZeroArg` (C17 6.2.5p1; 7.24.1p2,
7.24.2.1p2). -/
theorem memcpy_zero_fn_src_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 1 0 .whole) (.blk 3 0 .whole) 0) mcFn r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd hs =>
    cases hd
    cases hs with
    | blk h =>
      cases h with
      | blk hb _ ho => simp [mcFn] at hb; subst hb; simp [Block.isObject] at ho

/-- **An unlinked identifier at the same address is not picked**: in
`mcHi`, with identifiers 0 and 1 unlinked (supplied directly, standing
for two separate casts at a common boundary), the copy through `.amb 1 2 1 .whole` records the upper choice
for 1 only: `.amb 1 2 0 .whole` stays ambiguous, and `p - 1` through it is
still defined into block 1 (C17 6.5.6p8; TS 6010 user disambiguation),
in every step. The control of `memcpy_zero_linked_alias`. -/
theorem memcpy_zero_unlinked_kept :
    (∃ r m', Red ctxA (mcR (.amb 1 2 1 .whole) (.blk 0 0 .whole) 0) mcHi r m') ∧
      ∀ r m', Red ctxA (mcR (.amb 1 2 1 .whole) (.blk 0 0 .whole) 0) mcHi r m' →
        m'.norm (.amb 1 2 1 .whole) = .blk 2 0 .whole ∧ m'.norm (.amb 1 2 0 .whole) = .amb 1 2 0 .whole ∧
          Mem.PtrAdd m' (m'.norm (.amb 1 2 0 .whole)) (-1) (.blk 1 15 .whole) := by
  have hn : mcHi.norm (.amb 1 2 1 .whole) = .amb 1 2 1 .whole := by
    simp [Mem.norm, Mem.choiceOf, mcMem, Mem.aliveB, obj16]
  refine ⟨⟨_, _, .memcpyZero noConflict_nil3 rfl
    (by rw [hn]; exact .hi (mcHi_lo_bad mcHi rfl _) ⟨.ambHi rfl rfl rfl, _, rfl, (by zero_dst)⟩)
    (zs rfl rfl rfl (by decide))⟩, fun r m' h => ?_⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd hs =>
    rw [hn] at hd
    cases hd with
    | both h₁ => exact absurd h₁ (mcHi_lo_bad mcHi rfl _)
    | lo h₁ => exact absurd h₁ (mcHi_lo_bad mcHi rfl _)
    | hi =>
      cases hs with
      | blk =>
        have h0 : (mcHi.commit (.amb 1 2 1 .whole) true).norm (.amb 1 2 0 .whole) = .amb 1 2 0 .whole := by
          simp [Mem.norm, Mem.commit, Mem.choiceOf, Mem.aliveB, mcMem, obj16]
        refine ⟨by simp [Mem.norm, Mem.commit, Mem.choiceOf, mcMem], h0, ?_⟩
        rw [h0]
        exact .ambDown (blk := { obj16 (fun _ => .int 0) false with alive := true }) rfl rfl (by decide) (by decide)

/-- **A recorded upper choice is not revisited either**: block 1
writable, block 2 read-only, and an earlier use having picked the upper
block for `p`: `p` is `&b2[0]`, read-only, and `memcpy(p, s, 0)` has no
step, although the lower interpretation would be a valid destination
(C17 7.1.4p1, 7.24.1p2; the earlier choice stands). -/
theorem memcpy_zero_committed_upper_ro :
    ¬ ∃ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0)
      { mcMem true true false with ambChoice := fun k => if k = 0 then some true else none } r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd =>
    simp only [Mem.norm, Mem.choiceOf, mcMem] at hd
    cases hd with
    | blk h =>
      obtain ⟨-, _, hb, hw⟩ := h
      simp at hb; subst hb; simp [obj16, Block.isWritable] at hw

/-- **A source with two read-only candidates is kept, in every step**:
the copy from `p` between the read-only blocks 1 and 2, to `&b0[0]`,
leaves the memory as it is, so `p` stays ambiguous (C17 7.24.2.1p1,
7.24.1p2: writability is no part of the source's check). -/
theorem memcpy_zero_src_two_ro :
    ∀ r m', Red ctxA (mcR (.blk 0 0 .whole) (.amb 1 2 0 .whole) 0) (mcMem false true false) r m' →
      m' = mcMem false true false := by
  intro r m' h
  have hn2 : (mcMem false true false).norm (.amb 1 2 0 .whole) = .amb 1 2 0 .whole := by
    simp [Mem.norm, Mem.choiceOf, mcMem, Mem.aliveB, obj16]
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd hs =>
    cases hd
    rw [hn2] at hs
    cases hs with
    | both => rfl
    | lo _ h => exact absurd (.ambHi rfl rfl rfl) h
    | hi h _ => exact absurd (.ambLo rfl rfl rfl) h

/-- **A destination whose writable candidate died before the copy**:
block 1 read-only and block 2 writable (as an environment allocation
freed by a call in an operand would leave it), with block 2 freed before
any pick, `p` is just past the read-only block 1, and `memcpy(p, s, 0)`
has no step (C17 6.2.4p2, 7.1.4p1, 7.24.1p2). -/
theorem memcpy_zero_dst_upper_died :
    ¬ ∃ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) (mcHi.free 2 blk2) r m' := by
  rintro ⟨r, m', h⟩
  have hD : (mcHi.free 2 blk2).norm (.amb 1 2 0 .whole) = .blk 1 16 .whole := by
    simp [Mem.norm, Mem.free, Mem.update, Mem.choiceOf, Mem.aliveB, Mem.blockSize, mcMem, blk2, obj16]
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd =>
    rw [hD] at hd
    cases hd with
    | blk h =>
      obtain ⟨-, _, hb, hw⟩ := h
      simp [Mem.free, Mem.update, mcMem] at hb; subst hb; simp [obj16, Block.isWritable] at hw

/-- **`memcpy(p, p, 0)` with the lower pick**: block 1 writable, block 2
read-only, so the destination picks the lower block, and the source,
normalised after it by the rule's premises, is just past block 1, a
valid source (C17 6.5.6p8, 7.24.1p2, under the model's one-past
reading): the copy steps, and every step records exactly the lower
choice. -/
theorem memcpy_zero_same_amb_lo :
    (∃ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.amb 1 2 0 .whole) 0) (mcMem true true false) r m') ∧
      ∀ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.amb 1 2 0 .whole) 0) (mcMem true true false) r m' →
        m' = (mcMem true true false).commit (.amb 1 2 0 .whole) false := by
  have hn : (mcMem true true false).norm (.amb 1 2 0 .whole) = .amb 1 2 0 .whole := by
    simp [Mem.norm, Mem.choiceOf, mcMem, Mem.aliveB, obj16]
  have h1 : ((mcMem true true false).commit (.amb 1 2 0 .whole) false).norm (.amb 1 2 0 .whole) = .blk 1 16 .whole := by
    simp [Mem.norm, Mem.commit, Mem.choiceOf, Mem.blockSize, mcMem, obj16]
  have hno : ¬ Mem.ZeroDst (mcMem true true false) (.amb 1 2 0 .whole) 2 := fun ⟨_, _, hb, hw⟩ => by
    simp [mcMem] at hb; subst hb; simp [obj16, Block.isWritable] at hw
  refine ⟨⟨_, _, .memcpyZero noConflict_nil3 rfl
    (by rw [hn]; exact .lo ⟨.ambLo rfl rfl rfl, _, rfl, (by zero_dst)⟩ hno)
    (by rw [h1]; exact .blk (.blk (blk := { obj16 (fun _ => .int 0) true with alive := true }) rfl rfl rfl
      (by decide)))⟩, fun r m' h => ?_⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd hs =>
    rw [hn] at hd
    cases hd with
    | both _ h₂ => exact absurd h₂ hno
    | lo => rw [h1] at hs; cases hs; rfl
    | hi h _ => exact absurd ⟨.ambLo rfl rfl rfl, _, rfl, (by zero_dst)⟩ h

/-! ### Ambiguous pointers -/

/-- `mcMem` with its blocks exposed and placed one after another: block
2 at 0x1000, block 1 at 0x1010, block 0 at 0x1020; two
integer-to-pointer casts have been made (`ambNext`). -/
def chainMem (next : Nat := 2) : Mem :=
  { mcMem with
    blocks := fun b => (mcMem.blocks b).map fun blk =>
      { blk with addr := some (0x1000 + 16 * (2 - b)), exposed := true }
    ambNext := next }

/-- The two casts of the `chainMem` fixture: the cast of 0x1010, the first,
gives `.amb 2 1 0 .whole` (just past block 2, the start of block 1), and the cast
of 0x1020, the second, gives `.amb 1 0 1 .whole` (`Mem.IntToPtr.two`). -/
theorem chain_casts :
    Mem.IntToPtr (chainMem 0) 0x1010 (.amb 2 1 0 .whole) ∧ Mem.IntToPtr (chainMem 1) 0x1020 (.amb 1 0 1 .whole) :=
  ⟨.two (by decide) ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
      ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩ rfl rfl,
   .two (by decide) ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
      ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩ rfl rfl⟩

/-- **A copy picks the upper blocks.** In `chainMem`, `d` is `.amb 2 1 0 .whole`
and `s` is `.amb 1 0 1 .whole` (`chain_casts`): a copy of 16 bytes accesses the
upper block of each, block 1 from block 0, and afterwards `d` resolves
to `&b1[0]` and `s` to `&b0[0]` (`Mem.commit`, the first-use rule). -/
theorem memcpy_commits_amb :
    (∃ r m', Red ctxA (mcR (.amb 2 1 0 .whole) (.amb 1 0 1 .whole) 16) chainMem r m') ∧
      ∀ r m', Red ctxA (mcR (.amb 2 1 0 .whole) (.amb 1 0 1 .whole) 16) chainMem r m' →
        m'.norm (.amb 2 1 0 .whole) = .blk 1 0 .whole ∧ m'.norm (.amb 1 0 1 .whole) = .blk 0 0 .whole := by
  refine ⟨⟨_, _, .memcpy noConflict_nil3 (by decide) (.amb rfl rfl rfl (by decide) (aligned_one _ _))
    (.amb rfl rfl rfl (by decide) (aligned_one _ _)) rfl (by writable_bytes) rfl (.inl (by decide))⟩, fun r m' h => ?_⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy => constructor <;> rfl
  | memcpyZero _ hn => simp at hn

/-! ### Undefined copies -/

/-- Overlapping ranges are undefined (7.24.2.1p2): `memcpy(p + 4, p, 8)`. -/
theorem memcpy_overlap_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 0 4 .whole) (.blk 0 0 .whole) 8) mcMem r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ _ hd hs _ _ _ hov =>
    cases hd; cases hs
    rcases hov with h | h | h <;> simp at h
  | memcpyZero _ hn => simp at hn

/-- A copy past the end of the destination is undefined. -/
theorem memcpy_oob_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 1 1 .whole) (.blk 0 0 .whole) 16) mcMem r m' := by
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
theorem memcpy_src_oob_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 1 .whole) 16) mcMem r m' := by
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
theorem memcpy_readonly_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 4) (mcMem false) r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ _ hd _ hb hw =>
    cases hd
    simp only [mcMem] at hb
    simp at hb; subst hb
    simp [obj16, Block.WritableBytes, Block.WritableAt, Block.isWritable] at hw
  | memcpyZero _ hn => simp at hn

/-- A copy into a dead object is undefined (6.2.4p2). -/
theorem memcpy_dead_ub : ¬ ∃ r m', Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 4) (mcMem true false) r m' := by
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
    ¬ Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 4 [⟨true, 2, 0, 4, false, false, false, .plain⟩] [⟨false, 2, 0, 4, false, false, false, .plain⟩]) m r m' := by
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
    ¬ Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) n [⟨false, 3, 0, 4, false, false, false, .plain⟩] [] mcN [⟨true, 3, 0, 4, false, false, false, .plain⟩]) m r m' := by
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
theorem memcpy_inSlice : NodeInSlice T #[] mcN voidPtrTy := trivial

/-- A pointer to a `volatile int`. -/
def vintPtrTy : QualType := .mk (.pointer vintTy) {} none

/-- `__builtin_memcpy((void *)v, s, 16)` with `v` a `volatile int *`: the
call shape of a copy to an object defined `volatile`, through an explicit
cast to the builtin's `void *`. -/
def mcVolN : ExprNode :=
  .builtin .memcpy ⟨[.mk (.conv .pointerToPointer (ptrArg "v" vintPtrTy) true false []) voidPtrTy .rvalue default,
    ptrArg "s" cvoidPtrTy, ex (.intConst 16)]⟩ "__builtin_memcpy" false

/-- `mcMem` with block 0 (the source) or block 1 (the destination)
defined `volatile`. -/
def mcVolMem (src : Bool) : Mem :=
  { mcMem with blocks := fun b =>
      if b = 0 then some (obj16 srcBytes true (buf16 true src))
      else if b = 1 then some (obj16 (fun _ => .int 0) true (buf16 true !src))
      else mcMem.blocks b }

/-- **A copy to an object defined `volatile` is undefined** (C17 6.7.3p6:
the bytes are accessed as `unsigned char` objects, as the model reads 7.24.1p3;
`RedUB.volCopy`), with the destination a `volatile int *` cast to
`void *`: the builtin is in the slice, and `Red.memcpy` has a step, but
the redex is undefined. -/
theorem memcpy_volatile_dst_ub :
    NodeInSlice T #[] mcVolN voidPtrTy ∧
      Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 16 [] [] mcVolN) (mcVolMem false) (.val (.ptr (.blk 1 0 .whole)) [])
        (copied (mcVolMem false) 0 0 16) ∧
      RedUB ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 16 [] [] mcVolN) (mcVolMem false) :=
  ⟨trivial, .memcpy noConflict_nil3 (by decide) (.blk rfl rfl rfl (by decide) (aligned_one _ _))
    (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl (by writable_bytes) rfl (.inl (by decide)),
   .volCopy (q := .blk 1 0 .whole) (by decide) (.inl ⟨rfl, rfl⟩) (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl
     (Block.volBits_255 _ (Nat.le_refl _) (by decide) (by decide +kernel))⟩

/-- The call with its pointer operands evaluated and its count, the
constant `16`, not yet. -/
def mcVolCall : RExpr :=
  .op mcVolN voidPtrTy [.val (.ptr (.blk 1 0 .whole)) [], .val (.ptr (.blk 0 0 .whole)) [], .src (ex (.intConst 16))]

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
        (.expr (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 16 [] [] mcVolN) c k actA stk (mcVolMem false)) ∧
      Step L2 E log (.expr (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 16 [] [] mcVolN) c k actA stk (mcVolMem false)) none .wrong :=
  ⟨.exprStep mcVolCall_no_conflict (.of_plug rfl (.kid (i := 2) rfl .here)) .intConst,
   .exprUBSome (r' := .hole []) (e' := .hole []) .here memcpy_volatile_dst_ub.2.2⟩

/-- **So is a copy from one.** -/
theorem memcpy_volatile_src_ub : RedUB ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 16) (mcVolMem true) :=
  .volCopy (q := .blk 0 0 .whole) (by decide) (.inr ⟨rfl, rfl⟩) (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl
    (Block.volBits_255 _ (Nat.le_refl _) (by decide) (by decide +kernel))

/-- **A copy of 0 bytes accesses none**, and is not `RedUB.volCopy`. -/
theorem memcpy_volatile_zero_ok (h : RedUB ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 0) (mcVolMem false)) :
    ∃ m₁, Mem.RevealMore (mcVolMem false) m₁ ∧ ¬ ∃ r' m', Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 0) m₁ r' m' := by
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

/-- `ctxA` with a local `volatile int v`, so that `&v` designates an
object declared `volatile` (`namedObj`). -/
def ctxV : Ctx :=
  ⟨L2, { actA with body := { addBody with locals := #[{ name := "v", type := vintTy, align := 4, loc := default }] } }⟩

/-- `(void *)&v`. -/
def addrV : Ast.Expr :=
  .mk (.conv .pointerToPointer (.mk (.addrOf (.mk (.var (.local "v")) vintTy .lvalue default)) vintPtrTy .rvalue default)
    true false []) voidPtrTy .rvalue default

/-- `__builtin_memcpy((void *)&v, s, 0)` and `__builtin_memcpy(d, (void *)&v, 0)`. -/
def mcZVDst : ExprNode :=
  .builtin .memcpy ⟨[addrV, ptrArg "s" cvoidPtrTy, ex (.intConst 0)]⟩ "__builtin_memcpy" false
def mcZVSrc : ExprNode :=
  .builtin .memcpy ⟨[ptrArg "d" voidPtrTy, addrV, ex (.intConst 0)]⟩ "__builtin_memcpy" false

/-- **A copy of 0 bytes with a volatile object named as either operand
is not `RedUB.volCopy`**: the copy accesses no byte, so `(void *)&v`,
though it designates `v`, declared `volatile`, touches no bit of it
(`VolTouch`'s named shortcut asks an accessed bit), and the copy is
undefined only with no step (C17 7.24.1p2 still asks valid pointers). -/
theorem memcpy_zero_named_volatile_not_volCopy :
    (∀ (h : RedUB ctxV (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 0 [] [] mcZVDst) (mcVolMem false)),
      ∃ m₁, Mem.RevealMore (mcVolMem false) m₁ ∧ ¬ ∃ r' m', Red ctxV (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 0 [] [] mcZVDst) m₁ r' m') ∧
    (∀ (h : RedUB ctxV (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 0 [] [] mcZVSrc) (mcVolMem true)),
      ∃ m₁, Mem.RevealMore (mcVolMem true) m₁ ∧ ¬ ∃ r' m', Red ctxV (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 0 [] [] mcZVSrc) m₁ r' m') ∧
    ¬ VolTouch ctxV (addrObj addrV) (obj16 (fun _ => .int 0) true (buf16 true true)) 0 0 (fun _ => 255) := by
  have h3 : ¬ VolTouch ctxV (addrObj addrV) (obj16 (fun _ => .int 0) true (buf16 true true)) 0 0 (fun _ => 255) := by
    rintro (⟨-, j, k, h1, h2, -⟩ | ⟨r, -, j, k, h1, h2, -⟩) <;> omega
  refine ⟨fun h => ?_, fun h => ?_, h3⟩ <;>
  · cases h with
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
    Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 0) (mcVolMem false) (.val (.ptr (.blk 1 0 .whole)) []) (mcVolMem false) :=
  .memcpyZero noConflict_nil3 rfl (zd rfl rfl rfl (by decide) rfl (by decide +kernel)) (zs rfl rfl rfl (by decide))

/-- `mcHi` with the writable block 2 defined `volatile`, and every block
placed (block `b` at `0x1000 + 16 * b`), so that no refinement of the
placement changes it (`revealMore_placed`). -/
def volHiBlocks (b : BlockId) : Option Block :=
  Option.map (fun blk => { blk with addr := some (0x1000 + 16 * b) })
    (if b = 2 then some (obj16 (fun _ => .int 0) true (buf16 true true)) else mcHi.blocks b)

def mcVolHi : Mem := { mcHi with blocks := volHiBlocks }

/-- A memory whose blocks are all placed has no other refinement of its
placement (`Mem.Reveal.fresh` needs an unplaced block). -/
theorem revealMore_placed {m m₁ : Mem} (hp : ∀ b blk, m.blocks b = some blk → blk.addr ≠ none)
    (h : Mem.RevealMore m m₁) : m₁ = m := by
  induction h with
  | refl => rfl
  | step hr _ ih =>
    cases hr with
    | known => exact ih hp
    | fresh hb _ ha => exact absurd ha (hp _ _ hb)
  | dead hr _ ih =>
    cases hr with
    | fresh hb _ ha _ => exact absurd ha (hp _ _ hb)
    | _ => exact ih hp

theorem mcVolHi_placed : ∀ b blk, mcVolHi.blocks b = some blk → blk.addr ≠ none := by
  intro b blk h
  simp only [mcVolHi, volHiBlocks, Option.map_eq_some_iff] at h
  obtain ⟨_, -, rfl⟩ := h
  simp

theorem mcVolHi_norm : mcVolHi.norm (.amb 1 2 0 .whole) = .amb 1 2 0 .whole := by
  simp [Mem.norm, Mem.choiceOf, mcVolHi, volHiBlocks, mcMem, Mem.aliveB, obj16]

theorem mcVolHi_lo_bad (p : Ptr) : ¬ Mem.ZeroDst mcVolHi p 1 :=
  fun ⟨_, _, hb, hw⟩ => by simp [mcVolHi, volHiBlocks, mcMem] at hb; subst hb; simp [obj16, Block.isWritable] at hw

/-- **An empty copy picks a volatile candidate as any other**: `p`
between the end of the read-only block 1 and the start of the writable
volatile block 2 is a valid destination only as `&b2[0]`; every step
records that choice and accesses no byte, and the redex is not undefined
(C17 7.24.1p2, 6.7.3p6): not as a volatile copy (`RedUB.volCopy` needs a
positive count), nor in any refinement of the placement: the fully
placed `mcVolHi` has no refinement that changes it. -/
theorem memcpy_volatile_zero_amb :
    (∃ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) mcVolHi r m') ∧
      (∀ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) mcVolHi r m' → m' = mcVolHi.commit (.amb 1 2 0 .whole) true) ∧
      ¬ RedUB ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) mcVolHi := by
  have hstep : ∃ r m', Red ctxA (mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) mcVolHi r m' :=
    ⟨_, _, .memcpyZero noConflict_nil3 rfl
      (by rw [mcVolHi_norm]; exact .hi (mcVolHi_lo_bad _) ⟨.ambHi rfl rfl rfl, _, rfl, (by zero_dst)⟩)
      (zs rfl rfl rfl (by decide))⟩
  refine ⟨hstep, fun r m' h => ?_, fun h => ?_⟩
  · cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | memcpy _ hn => simp at hn
    | memcpyZero _ _ hd hs =>
      rw [mcVolHi_norm] at hd
      cases hd with
      | both h₁ => exact absurd h₁ (mcVolHi_lo_bad _)
      | lo h₁ => exact absurd h₁ (mcVolHi_lo_bad _)
      | hi => cases hs; rfl
  · cases h with
    | placed hm _ hn => rw [revealMore_placed mcVolHi_placed hm] at hn; exact hn hstep
    | nullptrAccess _ hm hn => rw [revealMore_placed mcVolHi_placed hm] at hn; exact hn hstep
    | bitField hm _ hn => rw [revealMore_placed mcVolHi_placed hm] at hn; exact hn hstep
    | volBitField ha => cases ha
    | volVa ha => cases ha
    | volAgg ha _ _ hc => cases ha <;> cases hc
    | volObj ha => simp [accessed, mcR] at ha
    | volCopy hn => simp at hn
    | picked _ hr => obtain ⟨_, _, _, _, ht, -⟩ := hr; cases ht

/-- `struct { unsigned char a[4]; volatile unsigned char b[12]; }`, entry
0 of its table: a volatile member after an ordinary one. -/
def partComp : Composite :=
  { tag := none, isUnion := false,
    members := #[{ name := some "a", type := fxArr (fxQ .uchar) 4, offset := 0, align := 1 },
      { name := some "b", type := fxArr (fxQ .uchar { volatile := true }) 12, offset := 4, align := 1 }],
    size := 16, align := 1, complete := true, hasFlexibleArray := false, packed := false }
def partTy : DeclTy :=
  .declared { target := .x86_64_linux, unit := 0, comps := #[partComp], enums := #[], type := .mk (.composite 0) {} none }

/-- `mcMem` with bytes 4 to 16 of the source volatile (an object with a
volatile member after an ordinary one). -/
def mcPartMem : Mem :=
  { mcMem with blocks := fun b => if b = 0 then some (obj16 srcBytes true partTy) else (mcMem).blocks b }

/-- **A copy of the ordinary bytes only is not `RedUB.volCopy`**: 4 bytes
from offset 0 of the source, none volatile, to the plain destination. -/
theorem memcpy_ordinary_part_not_volCopy (h : RedUB ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 4) mcPartMem) :
    ∃ m₁, Mem.RevealMore mcPartMem m₁ ∧ ¬ ∃ r' m', Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 4) m₁ r' m' := by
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
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hr <;>
      simp [mcPartMem, mcMem, obj16] at hb <;> subst hb <;>
      exact absurd hv (Block.not_volBits_of_noVolBitsB (by decide +kernel))

/-- **A copy of the volatile bytes is**: 4 bytes from offset 4 of the
same source (`RedUB.volCopy` at the offset `Mem.Resolve` gives). -/
theorem memcpy_volatile_part_ub : RedUB ctxA (mcR (.blk 1 0 .whole) (.blk 0 4 .whole) 4) mcPartMem :=
  .volCopy (q := .blk 0 4 .whole) (by decide) (.inr ⟨rfl, rfl⟩) (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl
    (Block.volBits_255 _ (Nat.le_refl _) (by decide) (by decide +kernel))

/-! ### Through a pointer to volatile (#1190 (a))

The intake admits a pointer to volatile as `__builtin_memcpy`'s source
when its explicit cast is to `void *` (`(void *)vp`; the implicit
conversion to `const void *` is the outer one it checks). With a
positive count and valid, non-overlapping buffers (7.24.1p2,
7.24.2.1p2), as here, and `mcMem`'s ordinary destination, the source
object decides: a copy from an object defined `volatile` is undefined,
and one from an ordinary object reached through a `volatile int *` is a
defined copy (C17 6.7.3p7, N1570's p6, asks the object's definition, not the
pointer's type). `RedUB.volCopy` checks both copied ranges, so a copy
into storage defined `volatile` is undefined too. -/

/-- `__builtin_memcpy(d, (void *)v, 16)` with `v` a `volatile int *`. -/
def mcVolSrcN : ExprNode :=
  .builtin .memcpy ⟨[ptrArg "d" voidPtrTy,
    .mk (.conv .pointerToPointer (ptrArg "v" vintPtrTy) true false []) voidPtrTy .rvalue default,
    ex (.intConst 16)]⟩ "__builtin_memcpy" false

/-- **From an ordinary object through a pointer to volatile, a defined
copy**: `Red.memcpy` has a step, and the redex is not `RedUB.volCopy`. -/
theorem memcpy_volPtr_plain_defined :
    Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 16 [] [] mcVolSrcN) mcMem (.val (.ptr (.blk 1 0 .whole)) [])
        (copied mcMem 0 0 16) ∧
      (RedUB ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 16 [] [] mcVolSrcN) mcMem →
        ∃ m₁, Mem.RevealMore mcMem m₁ ∧
          ¬ ∃ r' m', Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 16 [] [] mcVolSrcN) m₁ r' m') := by
  refine ⟨.memcpy noConflict_nil3 (by decide) (.blk rfl rfl rfl (by decide) (aligned_one _ _))
      (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl (by writable_bytes) rfl (.inl (by decide)), fun h => ?_⟩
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
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hr <;>
      simp [mcMem, obj16] at hb <;> subst hb <;>
      exact absurd hv (Block.not_volBits_of_noVolBitsB (by decide +kernel))

/-- **From an object defined `volatile` through it, undefined**
(`RedUB.volCopy`). -/
theorem memcpy_volPtr_volatile_ub :
    RedUB ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 16 [] [] mcVolSrcN) (mcVolMem true) :=
  .volCopy (q := .blk 0 0 .whole) (by decide) (.inr ⟨rfl, rfl⟩) (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl
    (Block.volBits_255 _ (Nat.le_refl _) (by decide) (by decide +kernel))

end VerifiedCC.C.SemTestsMemcpy
