/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTests

/-!
# Regression tests of the C semantics: compound assignment after a call

Definitions-only tests, like `SemTests.lean` (whose fixtures they reuse;
they import no other test file, so that a mutation another file's
proofs reject is still reported here).
A compound assignment is a single evaluation with respect to an
indeterminately sequenced call (C17 6.5.16.2p3), and its store needs the
value of its right operand, so it comes after every call evaluated
there, and so after that call's arguments (6.5.2.2p10). Its read of the
left operand does not conflict with an access that such a call's return
settled (`Touch.byCall`, `CompoundNoConflict`); `scripts/mutation-check.sh`
checks that each test rejects its mutation (docs/design/MUTATIONS.md,
*Compound assignment after a call*):

* `i += id(i++)`: `incr_call_compound_ok` (`Step.retInternal`,
  `Red.compound`);
* `x += f(x = 4)`: `assign_call_compound_ok` (`Red.compound`);
* `x += ext(x = 4)`, an external call: `ext_call_settles_by_call`
  (`Step.extRet`);
* `x += (f(x = 3), 4)`: the comma keeps the call's marker,
  `comma_after_call_compound_ok` (`Footprint.settle`, `Red.commaL`);
* `x += __builtin_popcount(x = 7)`: `builtin_call_compound_ok`
  (`Red.builtin`); the other builtins settle their operands as a call
  does too (`ovf_add_step` in `SemTestsOverflow.lean`,
  `memcpy_count_settled` and `memcpy_zero_result` in
  `SemTestsMemcpy.lean`: `Red.overflow`, `Red.memcpy`, `Red.memcpyZero`);
* `p += f(p = q)` on a pointer: `ptr_call_compound_ok`
  (`Red.ptrCompound`), and `p += (p = q, 1)` on the same memory is
  undefined, `ptr_comma_compound_ub`;
* a write after the call stays undefined: `x += (id(y = 1), x = 3, 4)`,
  `write_after_call_ub`, also when the call settled another write of the
  same object, `x += (id(x = 1), x = 3, 4)`,
  `same_object_write_after_call_ub`;
* the call's operands are saved in the caller's hole when it is entered:
  `call_entry_saves_arg_fp` in `SemTestsR2.lean` (`CallStep.internal`);
* a call after a sequence point settles the sequenced operators' first
  operands on the path to it as its own (`PlugRet`, `Step.retInternal`):
  `x += (x = 3, f())`, `x += (x = 3) && f()`, `x += (x = 0) || f()`,
  `x += (x = 3) ? f() : 0` are defined, `comma_before_call_compound_ok`,
  `and_before_call_compound_ok`, `or_before_call_compound_ok`,
  `cond_before_call_compound_ok`, and after an external call,
  `ext_comma_before_call_ok` (`Step.extRet`), and through two commas,
  `two_commas_before_call_compound_ok`; through an unsequenced node too,
  `nested_comma_before_call_settles`; but not an unsequenced operand's:
  `x += (x = 3) + f()` stays undefined, `sibling_before_call_ub`, and so
  does `x += (x = 3, 1) + f()`, whose comma is off the path to the call,
  `offpath_seq_before_call_ub`;
* a builtin after a sequence point settles it as a call's return does
  (`PlugRed`, `Step.exprStep`): `x += (x = 3, __builtin_popcount(15u))`,
  `popcount_after_seq_compound_ok`, and its `&&`, `||` and `?:` forms
  when they evaluate the builtin, `popcount_and_compound_ok`,
  `popcount_or_compound_ok`, `popcount_cond_compound_ok` (a skipped
  builtin settles nothing, `x += (x = 3) || __builtin_popcount(15u)` is
  undefined, `popcount_skipped_or_ub`); the overflow form,
  `overflow_after_seq_settles` (`Red.overflow`), and the `memcpy` forms,
  `memcpy_after_seq_compound_ok` (`Red.memcpyZero`) and
  `memcpy4_after_seq_compound_ok` (`Red.memcpy`); not by `Plug`,
  `popcount_after_seq_no_unmarked_step`; nor does it settle an unsequenced
  operand, `x += (x = 3) + __builtin_popcount(15u)` stays undefined,
  `sibling_before_builtin_ub`; any other redex's
  value leaves them unmarked, `x += (x = 3, 4)`, `const_after_seq_ub`;
* still undefined: `x += (x = 3, 4)` (`compound_read_conflict_ub`,
  `SemTestsR2.lean`), and `a[i] += f(i++)`, where the read of `i` in the
  left operand is unsequenced with the increment:
  `lhs_read_call_write_ub` (`CompoundNoConflict`).
-/

namespace VerifiedCC.C.SemTestsCompoundCall

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests

-- The trace before a step: the tests hold after any.
variable (log : List Event)

/-- An operand that touched nothing conflicts with no other. -/
theorem noConflict_nil_left (g : Footprint) : NoConflict [[], g] := by
  rintro i j f f' hij hf hf' ⟨x, hx, y, hy, -⟩
  match i, j, hf, hf' with
  | 0, _, hf, _ => cases hf; cases hx
  | _, 0, _, hf' => cases hf'; cases hy
  | 1, 1, _, _ => exact hij rfl
  | _ + 2, _, hf, _ => cases hf
  | _, _ + 2, _, hf' => cases hf'

theorem aligned_of (m : Mem) (b : BlockId) (blk : Block) (off al : Nat) (hb : m.blocks b = some blk)
    (h₁ : al ∣ blk.align) (h₂ : al ∣ off) : Mem.Aligned m (.blk b off) al := by
  intro pl hc
  have h := (hc.1.1 b blk hb).1
  simp only [Mem.locOf]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans h₁ (Nat.dvd_of_mod_eq_zero h)) h₂)

theorem exposeInts (m : Mem) : ∀ l : List (BitVec 8), Mem.ExposeFrags m (l.map .int) m
  | [] => .nil
  | _ :: l => .other (fun _ _ h => by cases h) (exposeInts m l)

/-- `x += _` on the `int` `x`. -/
def compNode : ExprNode :=
  .compoundAssign .add (.signed 32) (ex (.var (.local "x"))) (ex (.intConst 0)) intTy .usualArith .assign false

def ptrTy : QualType := .mk (.pointer intTy) {} none

/-- `p += _` on the `int *` `p`. -/
def ptrCompNode : ExprNode := .ptrCompoundAssign (.mk (.var (.local "p")) ptrTy .lvalue default) (ex (.intConst 0)) 4 false

/-- `_, 0`. -/
def commaNode : ExprNode := .comma (ex (.intConst 0)) (ex (.intConst 0))

/-- `__builtin_popcount(_)`. -/
def popNode : ExprNode := .builtin (.popcount 32) ⟨[ex (.var (.local "x"))]⟩ "" false

/-- An 8-byte `int` pair object, aligned to 4, whose first `int` is `v`
(`v < 256`). -/
def memI (v : BitVec 8) : Mem :=
  mem1 { blk0 8 4 (.object true) .unit none false with contents := fun i => if i = 0 then .int v else .int 0 }

/-- The accesses of `i++` on the `int` at block 0. -/
def incFp : Footprint := [⟨false, 0, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, false, false, false, .plain⟩]

/-- They, settled by the call they are an argument of. -/
def incFpCall : Footprint := [⟨false, 0, 0, 4, true, true, false, .plain⟩, ⟨true, 0, 0, 4, true, true, false, .plain⟩]

/-- The write of `x = 4` (or `x = 7`) to the `int` at block 0. -/
def wrFp : Footprint := [⟨true, 0, 0, 4, false, false, false, .plain⟩]

/-- That write, settled by a call. -/
def wrFpCall : Footprint := [⟨true, 0, 0, 4, true, true, false, .plain⟩]

/-- The compound assignment `x += y` with the right operand evaluated,
`fp` its footprint. -/
def compR (y : Int) (fp : Footprint) : RExpr := .op compNode intTy [.loc (.blk 0 0) [], .val (.int y) fp]

/-- The `int` at block 0 of `m` is `n`. -/
def HoldsI (m : Mem) (n : Int) : Prop :=
  ∃ m'', m.Load (.int 4 true) 4 (.blk 0 0) 0 0 m'' (.int n)

/-- The step of `x += y` with `x` at `v`, its right operand's footprint
`fp`, when the operands do not conflict: it stores and yields the sum
(for numerals `v`, `y`, a concrete `fp` and the sum `r`). -/
macro "compoundStep" v:term:max r:term:max : tactic => `(tactic| (
  refine ⟨_, _, .compound (c := .int 4 true) (al := 4) (b := 0) (off := 0) (s := true) (w := 32)
    (m₁ := (memI $v).commit (.blk 0 0) true) (m₂ := (memI $v).commit (.blk 0 0) true)
    (m₃ := (memI $v).commit (.blk 0 0) true) rfl rfl
    ⟨noConflict_nil_left _, by unfold Conflict Touch.Same; decide⟩
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl
      (.int (ints := [$v, 0, 0, 0]) (exposeInts _ [$v, 0, 0, 0]) rfl)) (by simp))
    (.int (.inr (.inl rfl)) rfl rfl) rfl rfl (.int (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4)))
      rfl rfl rfl) (by unfold WriteClash Touch.Same; decide), ?_⟩
  exact ⟨_, .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl
    (.int (ints := [$r, 0, 0, 0]) (exposeInts _ [$r, 0, 0, 0]) rfl)⟩))

/-- `compoundStep` in a memory other than `memI v`, whose `int` at
block 0 is still `v` (the memory left by a builtin's store). -/
macro "compoundStepAt" v:term:max r:term:max : tactic => `(tactic| (
  refine ⟨_, _, .compound (c := .int 4 true) (al := 4) (b := 0) (off := 0) (s := true) (w := 32) rfl rfl
    ⟨noConflict_nil_left _, by unfold Conflict Touch.Same; decide⟩
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl
      (.int (ints := [$v, 0, 0, 0]) (exposeInts _ [$v, 0, 0, 0]) rfl)) (by simp))
    (.int (.inr (.inl rfl)) rfl rfl) rfl rfl (.int (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4)))
      rfl rfl rfl) (by unfold WriteClash Touch.Same; decide), ?_⟩
  exact ⟨_, .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl
    (.int (ints := [$r, 0, 0, 0]) (exposeInts _ [$r, 0, 0, 0]) rfl)⟩))

/-- `i += id(i++)` with `i` at 5 (C17 6.5.2.2p10, 6.5.16.2p3): the
increment is made before `id` is called, which returns 5; the compound
assignment comes after the call, so it reads 6, and stores 11. -/
theorem incr_call_compound_ok (E : EnvSpec) :
    Step L2 E log (.ret (.int 5) .stop actA [.internal (.op compNode intTy [.loc (.blk 0 0) [], .hole incFp])
        .discard .stop actA] (memI 6)) none (.expr (compR 5 incFpCall) .discard .stop actA [] (memI 6)) ∧
      ∃ fp m', Red ctxA (compR 5 incFpCall) (memI 6) (.val (.int 11) fp) m' ∧ HoldsI m' 11 := by
  refine ⟨.retInternal (by simp [Passable, Val.Indet]) (.kid (i := 1) rfl .here), ?_⟩
  compoundStep 6 11

/-- `x += f(x = 4)` (C17 6.5.2.2p10, 6.5.16.2p3) with `f` returning 40:
the assignment is made before `f` is called, and the compound assignment
after it, so it reads 4, and stores 44. -/
theorem assign_call_compound_ok (E : EnvSpec) :
    Step L2 E log (.ret (.int 40) .stop actA [.internal (.op compNode intTy [.loc (.blk 0 0) [], .hole wrFp])
        .discard .stop actA] (memI 4)) none (.expr (compR 40 wrFpCall) .discard .stop actA [] (memI 4)) ∧
      ∃ fp m', Red ctxA (compR 40 wrFpCall) (memI 4) (.val (.int 44) fp) m' ∧ HoldsI m' 44 := by
  refine ⟨.retInternal (by simp [Passable, Val.Indet]) (.kid (i := 1) rfl .here), ?_⟩
  compoundStep 4 44

/-- `x += f(x = 4)` with `f` external, returning 0 (`retZeroSpec`): its
return settles the argument's write as the call's, as an internal
return does (`Step.extRet`; the pending frame holds the argument, 4, as
the external call encoded it), so the compound assignment stores 4. -/
theorem ext_call_settles_by_call :
    Step L2 retZeroSpec log (.wait [.pending "f" [.mk 32 4] [] intTy (.op compNode intTy [.loc (.blk 0 0) [], .hole wrFp])
        .discard .stop actA] (memI 4)) (some (.extRet (some (.mk 32 0)) []))
      (.expr (compR 0 wrFpCall) .discard .stop actA [] (memI 4)) ∧
      ∃ fp m', Red ctxA (compR 0 wrFpCall) (memI 4) (.val (.int 4) fp) m' ∧ HoldsI m' 4 := by
  refine ⟨.extRet (by simp [retZeroSpec]) .nil (.val (.int (k := .int) (n := 4) (by decide) rfl rfl))
    (.kid (i := 1) rfl .here), ?_⟩
  compoundStep 4 4

/-- `_, 4`. -/
def comma4 : ExprNode := .comma (ex (.intConst 0)) (ex (.intConst 4))

/-- `x += (f(x = 3), 4)` with `f` returning 0, as one chain of steps:
the comma's sequence point keeps the marker of the call that settled the
write (`Footprint.settle`, `Red.commaL`), the right operand `4` is
evaluated, the completed comma keeps the marker in its value's
footprint (`Red.valR`), and the compound assignment, after the call,
reads 3 and stores 7. -/
theorem comma_after_call_compound_ok (m : Mem) :
    Red ctxA (.op comma4 intTy [.val (.int 0) wrFpCall]) m
      (.seqd comma4 intTy wrFpCall (.src (ex (.intConst 4)))) m ∧
    Red ctxA (.src (ex (.intConst 4))) m (.val (.int 4) []) m ∧
    Red ctxA (.seqd comma4 intTy wrFpCall (.val (.int 4) [])) m (.val (.int 4) wrFpCall) m ∧
      ∃ fp m', Red ctxA (compR 4 wrFpCall) (memI 3) (.val (.int 7) fp) m' ∧ HoldsI m' 7 := by
  refine ⟨.commaL (k := .val (.int 0) wrFpCall) rfl, .intConst, .valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩), ?_⟩
  compoundStep 3 7

/-- `x += (id(y = 1), x = 3, 4)`, with `y` the `int` after `x`: the call
settles the write of `y` as its own, but the write of `x` comes after
the call, settled only by the comma, and stays unsequenced with the
read of `x` (C17 6.5p2): undefined. A call in the right operand exempts
only the accesses it settled. -/
theorem write_after_call_ub (m m' : Mem) (r' : RExpr) :
    ¬ Red ctxA (compR 4 [⟨true, 0, 4, 4, true, true, false, .plain⟩, ⟨true, 0, 0, 4, true, false, false, .plain⟩]) m r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | compound _ hacc hnc hl =>
    have : accessOf ctxA.L.target (ex (.var (.local "x"))).ty = some (.int 4 true, 4) := rfl
    rw [this] at hacc; cases hacc
    obtain ⟨_, _, hl⟩ := hl.toLoad
    cases hl with
    | mk hr _ _ =>
      cases hr with
      | blk => exact hnc.2 (by unfold Conflict Touch.Same; decide)
  | fcompound _ _ _ _ _ _ ha => cases ha

/-- `x += (id(x = 1), x = 3, 4)`: the first write of `x` is settled by
the call, the second, after the call, only by the comma, and it stays
unsequenced with the read of `x` (C17 6.5p2): undefined. The exemption
is of the accesses the call settled, not of their object. -/
theorem same_object_write_after_call_ub (m m' : Mem) (r' : RExpr) :
    ¬ Red ctxA (compR 4 [⟨true, 0, 0, 4, true, true, false, .plain⟩, ⟨true, 0, 0, 4, true, false, false, .plain⟩]) m r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | compound _ hacc hnc hl =>
    have : accessOf ctxA.L.target (ex (.var (.local "x"))).ty = some (.int 4 true, 4) := rfl
    rw [this] at hacc; cases hacc
    obtain ⟨_, _, hl⟩ := hl.toLoad
    cases hl with
    | mk hr _ _ =>
      cases hr with
      | blk => exact hnc.2 (by unfold Conflict Touch.Same; decide)
  | fcompound _ _ _ _ _ _ ha => cases ha

/-- The write of `x = 3`, settled by a sequence point (the first operand
of `,`, `&&`, `||` or `?:`), but not by a call. -/
def wrFpSeq : Footprint := [⟨true, 0, 0, 4, true, false, false, .plain⟩]

/-- `_ && _`, `_ || _` and `_ ? _ : _`. -/
def andNode : ExprNode := .logAnd (ex (.intConst 0)) (ex (.intConst 0))
def orNode : ExprNode := .logOr (ex (.intConst 0)) (ex (.intConst 0))
def condNode : ExprNode := .cond (ex (.intConst 0)) (ex (.intConst 0)) (ex (.intConst 0))

/-- `x += r` with `x` at block 0, the right operand `r` as far as
evaluated. -/
def compE (r : RExpr) : RExpr := .op compNode intTy [.loc (.blk 0 0) [], r]

/-- The suspended caller of `f` in `x += r`, `r` with `f`'s hole. -/
def retTo (v : Int) (r : RExpr) (m : Mem) : State :=
  .ret (.int v) .stop actA [.internal (compE r) .discard .stop actA] m

/-- `x += (x = 3, f())` with `f` returning 4 (C17 6.5.17p2, 6.5.2.2p10,
6.5.16.2p3): the comma orders the write before the call, and the
compound assignment comes after the call, so it reads 3 and stores 7.
`f`'s return settles the comma's first operand as its own (`PlugRet`),
the comma's value keeps the marker (`Red.valR`), and the read of `x`
does not conflict with it (`CompoundNoConflict`). -/
theorem comma_before_call_compound_ok (E : EnvSpec) (m : Mem) :
    Step L2 E log (retTo 4 (.seqd commaNode intTy wrFpSeq (.hole [])) (memI 3)) none
      (.expr (compE (.seqd commaNode intTy wrFpCall (.val (.int 4) []))) .discard .stop actA [] (memI 3)) ∧
    Red ctxA (.seqd commaNode intTy wrFpCall (.val (.int 4) [])) m (.val (.int 4) wrFpCall) m ∧
      ∃ fp m', Red ctxA (compR 4 wrFpCall) (memI 3) (.val (.int 7) fp) m' ∧ HoldsI m' 7 := by
  refine ⟨.retInternal (by simp [Passable, Val.Indet]) (.kid (i := 1) rfl (.seqd .here)),
    .valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩), ?_⟩
  compoundStep 3 7

/-- `x += (x = 3, ext())` with `ext` external, returning 0 (`retZeroSpec`):
its return settles the comma's first operand as its own, as an internal
return does (`Step.extRet`, `PlugRet`), so the compound assignment
reads 3 and stores 3. -/
theorem ext_comma_before_call_ok :
    Step L2 retZeroSpec log (.wait [.pending "f" [] [] intTy (compE (.seqd commaNode intTy wrFpSeq (.hole [])))
        .discard .stop actA] (memI 3)) (some (.extRet (some (.mk 32 0)) []))
      (.expr (compE (.seqd commaNode intTy wrFpCall (.val (.int 0) []))) .discard .stop actA [] (memI 3)) ∧
      ∃ fp m', Red ctxA (compR 0 wrFpCall) (memI 3) (.val (.int 3) fp) m' ∧ HoldsI m' 3 := by
  refine ⟨.extRet (by simp [retZeroSpec]) .nil (.val (.int (k := .int) (n := 4) (by decide) rfl rfl))
    (.kid (i := 1) rfl (.seqd .here)), ?_⟩
  compoundStep 3 3

/-- `x += (x = 3) && f()` with `f` returning 4: `&&` orders the write
before the call (C17 6.5.13p4), so the compound assignment reads 3 and
adds the `&&`'s 1, storing 4 (`PlugRet` through the `&&`, then
`Red.logR`). -/
theorem and_before_call_compound_ok (E : EnvSpec) (m : Mem) :
    Red ctxA (.op andNode intTy [.val (.int 3) wrFp]) m (.seqd andNode intTy wrFpSeq (.src (ex (.intConst 0)))) m ∧
    Step L2 E log (retTo 4 (.seqd andNode intTy wrFpSeq (.hole [])) (memI 3)) none
      (.expr (compE (.seqd andNode intTy wrFpCall (.val (.int 4) []))) .discard .stop actA [] (memI 3)) ∧
    Red ctxA (.seqd andNode intTy wrFpCall (.val (.int 4) [])) m (.val (.int 1) wrFpCall) m ∧
      ∃ fp m', Red ctxA (compR 1 wrFpCall) (memI 3) (.val (.int 4) fp) m' ∧ HoldsI m' 4 := by
  refine ⟨.logAndL (t := true) rfl, .retInternal (by simp [Passable, Val.Indet]) (.kid (i := 1) rfl (.seqd .here)),
    .logR (t := true) (.inl ⟨_, _, rfl⟩) rfl, ?_⟩
  compoundStep 3 4

/-- `x += (x = 0) || f()` with `f` returning 4: `||` evaluates `f()`
after the write (C17 6.5.14p4), so the compound assignment reads 0 and
stores 1. -/
theorem or_before_call_compound_ok (E : EnvSpec) (m : Mem) :
    Red ctxA (.op orNode intTy [.val (.int 0) wrFp]) m (.seqd orNode intTy wrFpSeq (.src (ex (.intConst 0)))) m ∧
    Step L2 E log (retTo 4 (.seqd orNode intTy wrFpSeq (.hole [])) (memI 0)) none
      (.expr (compE (.seqd orNode intTy wrFpCall (.val (.int 4) []))) .discard .stop actA [] (memI 0)) ∧
    Red ctxA (.seqd orNode intTy wrFpCall (.val (.int 4) [])) m (.val (.int 1) wrFpCall) m ∧
      ∃ fp m', Red ctxA (compR 1 wrFpCall) (memI 0) (.val (.int 1) fp) m' ∧ HoldsI m' 1 := by
  refine ⟨.logOrL (t := false) rfl, .retInternal (by simp [Passable, Val.Indet]) (.kid (i := 1) rfl (.seqd .here)),
    .logR (t := true) (.inr ⟨_, _, rfl⟩) rfl, ?_⟩
  compoundStep 0 1

/-- `x += (x = 3) ? f() : 0` with `f` returning 4: `?:` orders the write
before the call (C17 6.5.15p4), so the compound assignment reads 3 and
stores 7. -/
theorem cond_before_call_compound_ok (E : EnvSpec) (m : Mem) :
    Red ctxA (.op condNode intTy [.val (.int 3) wrFp]) m (.seqd condNode intTy wrFpSeq (.src (ex (.intConst 0)))) m ∧
    Step L2 E log (retTo 4 (.seqd condNode intTy wrFpSeq (.hole [])) (memI 3)) none
      (.expr (compE (.seqd condNode intTy wrFpCall (.val (.int 4) []))) .discard .stop actA [] (memI 3)) ∧
    Red ctxA (.seqd condNode intTy wrFpCall (.val (.int 4) [])) m (.val (.int 4) wrFpCall) m ∧
      ∃ fp m', Red ctxA (compR 4 wrFpCall) (memI 3) (.val (.int 7) fp) m' ∧ HoldsI m' 7 := by
  refine ⟨.condL (b := true) rfl, .retInternal (by simp [Passable, Val.Indet]) (.kid (i := 1) rfl (.seqd .here)),
    .valR (.inl ⟨_, _, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩), ?_⟩
  compoundStep 3 7

/-- `x += ((x = 3, f()), 0)` with `f` returning 4: the call is in the
first operand of the outer comma, and its return settles the inner
comma's first operand, which is on the path to it, and not the outer
comma's, whose first operand is the one still running (`PlugRet`). -/
theorem nested_comma_before_call_settles (E : EnvSpec) :
    Step L2 E log (retTo 4 (.op commaNode intTy [.seqd commaNode intTy wrFpSeq (.hole [])]) (memI 3)) none
      (.expr (compE (.op commaNode intTy [.seqd commaNode intTy wrFpCall (.val (.int 4) [])])) .discard .stop
        actA [] (memI 3)) :=
  .retInternal (by simp [Passable, Val.Indet]) (.kid (i := 1) rfl (.kid (i := 0) rfl (.seqd .here)))

/-- `x += (x = 3, (x = 4, f()))` with `f` returning 4: the return
settles the first operands of both commas on the path to it, so the
compound assignment reads 4 and stores 8. -/
theorem two_commas_before_call_compound_ok (E : EnvSpec) (m : Mem) :
    Step L2 E log (retTo 4 (.seqd commaNode intTy wrFpSeq (.seqd commaNode intTy wrFpSeq (.hole []))) (memI 4)) none
      (.expr (compE (.seqd commaNode intTy wrFpCall (.seqd commaNode intTy wrFpCall (.val (.int 4) []))))
        .discard .stop actA [] (memI 4)) ∧
    Red ctxA (.seqd commaNode intTy wrFpCall (.val (.int 4) [])) m (.val (.int 4) wrFpCall) m ∧
    Red ctxA (.seqd commaNode intTy wrFpCall (.val (.int 4) wrFpCall)) m (.val (.int 4) (wrFpCall ++ wrFpCall)) m ∧
      ∃ fp m', Red ctxA (compR 4 (wrFpCall ++ wrFpCall)) (memI 4) (.val (.int 8) fp) m' ∧ HoldsI m' 8 := by
  refine ⟨.retInternal (by simp [Passable, Val.Indet]) (.kid (i := 1) rfl (.seqd (.seqd .here))),
    .valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩), .valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩), ?_⟩
  compoundStep 4 8

/-- The read of `x` against a write the right operand settled only by a
sequence point: no step (C17 6.5p2). -/
theorem compound_seq_write_ub (y : Int) (m' : Mem) (r' : RExpr) : ¬ Red ctxA (compR y wrFpSeq) (memI 3) r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | compound _ hacc hnc hl =>
    have : accessOf ctxA.L.target (ex (.var (.local "x"))).ty = some (.int 4 true, 4) := rfl
    rw [this] at hacc; cases hacc
    obtain ⟨_, _, hl⟩ := hl.toLoad
    cases hl with
    | mk hr _ _ =>
      cases hr with
      | blk => exact hnc.2 (by unfold Conflict Touch.Same; decide)
  | fcompound _ _ _ _ _ _ ha => cases ha

/-- `x += (x = 3) + f()` with `f` returning 4: the write is in an
operand of `+`, unsequenced with the call, so the return does not settle
it (`PlugRet` settles only sequenced operators' first operands): it may
come after the call, and stays unsequenced with the read of `x` (C17
6.5p2, 6.5.2.2p10). Undefined. -/
theorem sibling_before_call_ub (E : EnvSpec) (m' : Mem) (r' : RExpr) :
    Step L2 E log (retTo 4 (.op plusNode intTy [.val (.int 3) wrFp, .hole []]) (memI 3)) none
      (.expr (compE (.op plusNode intTy [.val (.int 3) wrFp, .val (.int 4) []])) .discard .stop actA [] (memI 3)) ∧
    ¬ Red ctxA (compR 7 wrFp) (memI 3) r' m' := by
  refine ⟨.retInternal (by simp [Passable, Val.Indet]) (.kid (i := 1) rfl (.kid (i := 1) rfl .here)),
    VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _⟩
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | compound _ hacc hnc hl =>
    have : accessOf ctxA.L.target (ex (.var (.local "x"))).ty = some (.int 4 true, 4) := rfl
    rw [this] at hacc; cases hacc
    obtain ⟨_, _, hl⟩ := hl.toLoad
    cases hl with
    | mk hr _ _ =>
      cases hr with
      | blk => exact hnc.2 (by unfold Conflict Touch.Same; decide)
  | fcompound _ _ _ _ _ _ ha => cases ha

/-- `x += (x = 3, 1) + f()` with `f` returning 4, the comma's first
operand evaluated when `f` returns: the comma is an operand of `+`, not
on the path to the call, so the return leaves its write unmarked; it may
come after the call, and the compound assignment, on `+`'s value, has no
step (C17 6.5p2, 6.5.2.2p10). -/
theorem offpath_seq_before_call_ub (E : EnvSpec) (m' : Mem) (r' : RExpr) :
    Step L2 E log (retTo 4 (.op plusNode intTy [.seqd commaNode intTy wrFpSeq (.src (ex (.intConst 1))), .hole []])
        (memI 3)) none
      (.expr (compE (.op plusNode intTy [.seqd commaNode intTy wrFpSeq (.src (ex (.intConst 1))), .val (.int 4) []]))
        .discard .stop actA [] (memI 3)) ∧
      ¬ Red ctxA (compR 5 wrFpSeq) (memI 3) r' m' :=
  ⟨.retInternal (by simp [Passable, Val.Indet]) (.kid (i := 1) rfl (.kid (i := 1) rfl .here)),
    compound_seq_write_ub 5 m' r'⟩

/-! ### A builtin after a sequence point

A builtin's value fills its position as a returning call's does
(`PlugRed`, `Step.exprStep`): it settles the sequenced operators' first
operands on the path to it as its own (`PlugRet`), under the profile's
reading of the builtins as calls (C17 6.5.2.2p10). So `x += (x = 3,
__builtin_popcount(15u))`, its `&&`, `||` and `?:` forms, and its forms
with an overflow-checking builtin and `__builtin_memcpy`, are defined.
Each test takes the builtin's actual step. -/

theorem touched_get_le : ∀ (kids : List RExpr) (i : Nat) (k : RExpr), kids[i]? = some k →
    k.touched.length ≤ (touchedList kids).length
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by simp at h; subst h; simp [touchedList]
  | _ :: ks, i + 1, k, h => by
    simp at h; have := touched_get_le ks i k h; simp [touchedList]; omega

theorem touched_two_le : ∀ (kids : List RExpr) (i j : Nat) (ki kj : RExpr), i ≠ j → kids[i]? = some ki →
    kids[j]? = some kj → ki.touched.length + kj.touched.length ≤ (touchedList kids).length
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, 0, 0, _, _, h, _, _ => absurd rfl h
  | _ :: ks, 0, j + 1, _, kj, _, hi, hj => by
    simp at hi hj; subst hi; have := touched_get_le ks j kj hj; simp [touchedList]; omega
  | _ :: ks, i + 1, 0, ki, _, _, hi, hj => by
    simp at hi hj; subst hj; have := touched_get_le ks i ki hi; simp [touchedList]; omega
  | _ :: ks, i + 1, j + 1, ki, kj, h, hi, hj => by
    simp at hi hj
    have := touched_two_le ks i j ki kj (fun e => h (by rw [e])) hi hj
    simp [touchedList]; omega

theorem plug_touched_le {e n ty kids r' e'} (h : Plug e (.op n ty kids) r' e') :
    (touchedList kids).length ≤ e.touched.length := by
  generalize hr : RExpr.op n ty kids = r at h
  induction h with
  | here => subst hr; simp [RExpr.touched]
  | kid hk _ ih => have := touched_get_le _ _ _ hk; have := ih hr; simp [RExpr.touched]; omega
  | seqd _ ih => have := ih hr; simp [RExpr.touched]; omega
  | pend _ ih => have := ih hr; simp [RExpr.touched]; omega

/-- An expression that has made at most one access has no unsequenced
conflict. -/
theorem noConflict_le1 (e : RExpr) (h : e.touched.length ≤ 1) : ¬ ExprConflict e := by
  rintro ⟨n, ty, kids, r', e', hp, i, j, ki, kj, hij, hi, hj, x, hx, y, hy, -⟩
  have h1 := touched_two_le kids i j ki kj hij (unseqKids_getElem? hi) (unseqKids_getElem? hj)
  have h2 := plug_touched_le hp
  have := List.length_pos_of_mem hx
  have := List.length_pos_of_mem hy
  omega

/-- `x += (x = 3, __builtin_popcount(15u))` (`Red.builtin`): the
builtin's value settles the comma's first operand as its own, the
comma's value keeps the marker, and the compound assignment reads 3 and
stores 7. -/
theorem popcount_after_seq_compound_ok (E : EnvSpec) (m : Mem) :
    Step L2 E log (.expr (compE (.seqd commaNode intTy wrFpSeq (.op popNode intTy [.val (.int 15) []])))
        .discard .stop actA [] (memI 3)) none
      (.expr (compE (.seqd commaNode intTy wrFpCall (.val (.int 4) []))) .discard .stop actA [] (memI 3)) ∧
    Red ctxA (.seqd commaNode intTy wrFpCall (.val (.int 4) [])) m (.val (.int 4) wrFpCall) m ∧
      ∃ fp m', Red ctxA (compR 4 wrFpCall) (memI 3) (.val (.int 7) fp) m' ∧ HoldsI m' 7 := by
  refine ⟨.exprStep (noConflict_le1 _ (by decide))
    (by unfold PlugRed; split; exact .kid (i := 1) rfl (.seqd .here); exact absurd rfl ‹_›)
    (.builtin (by decide)), .valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩), ?_⟩
  compoundStep 3 7

/-- `x += (x = 3) && __builtin_popcount(15u)`: the compound assignment
reads 3 and adds the `&&`'s 1, storing 4 (C17 6.5.13p4). -/
theorem popcount_and_compound_ok (E : EnvSpec) (m : Mem) :
    Step L2 E log (.expr (compE (.seqd andNode intTy wrFpSeq (.op popNode intTy [.val (.int 15) []])))
        .discard .stop actA [] (memI 3)) none
      (.expr (compE (.seqd andNode intTy wrFpCall (.val (.int 4) []))) .discard .stop actA [] (memI 3)) ∧
    Red ctxA (.seqd andNode intTy wrFpCall (.val (.int 4) [])) m (.val (.int 1) wrFpCall) m ∧
      ∃ fp m', Red ctxA (compR 1 wrFpCall) (memI 3) (.val (.int 4) fp) m' ∧ HoldsI m' 4 := by
  refine ⟨.exprStep (noConflict_le1 _ (by decide))
    (by unfold PlugRed; split; exact .kid (i := 1) rfl (.seqd .here); exact absurd rfl ‹_›)
    (.builtin (by decide)), .logR (t := true) (.inl ⟨_, _, rfl⟩) rfl, ?_⟩
  compoundStep 3 4

/-- `x += (x = 0) || __builtin_popcount(15u)`: the compound assignment
reads 0 and stores 1 (C17 6.5.14p4). -/
theorem popcount_or_compound_ok (E : EnvSpec) (m : Mem) :
    Step L2 E log (.expr (compE (.seqd orNode intTy wrFpSeq (.op popNode intTy [.val (.int 15) []])))
        .discard .stop actA [] (memI 0)) none
      (.expr (compE (.seqd orNode intTy wrFpCall (.val (.int 4) []))) .discard .stop actA [] (memI 0)) ∧
    Red ctxA (.seqd orNode intTy wrFpCall (.val (.int 4) [])) m (.val (.int 1) wrFpCall) m ∧
      ∃ fp m', Red ctxA (compR 1 wrFpCall) (memI 0) (.val (.int 1) fp) m' ∧ HoldsI m' 1 := by
  refine ⟨.exprStep (noConflict_le1 _ (by decide))
    (by unfold PlugRed; split; exact .kid (i := 1) rfl (.seqd .here); exact absurd rfl ‹_›)
    (.builtin (by decide)), .logR (t := true) (.inr ⟨_, _, rfl⟩) rfl, ?_⟩
  compoundStep 0 1

/-- `x += (x = 3) ? __builtin_popcount(15u) : 0`: the compound
assignment reads 3 and stores 7 (C17 6.5.15p4). -/
theorem popcount_cond_compound_ok (E : EnvSpec) (m : Mem) :
    Step L2 E log (.expr (compE (.seqd condNode intTy wrFpSeq (.op popNode intTy [.val (.int 15) []])))
        .discard .stop actA [] (memI 3)) none
      (.expr (compE (.seqd condNode intTy wrFpCall (.val (.int 4) []))) .discard .stop actA [] (memI 3)) ∧
    Red ctxA (.seqd condNode intTy wrFpCall (.val (.int 4) [])) m (.val (.int 4) wrFpCall) m ∧
      ∃ fp m', Red ctxA (compR 4 wrFpCall) (memI 3) (.val (.int 7) fp) m' ∧ HoldsI m' 7 := by
  refine ⟨.exprStep (noConflict_le1 _ (by decide))
    (by unfold PlugRed; split; exact .kid (i := 1) rfl (.seqd .here); exact absurd rfl ‹_›)
    (.builtin (by decide)), .valR (.inl ⟨_, _, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩), ?_⟩
  compoundStep 3 7

/-- `_ || __builtin_popcount(15u)`. -/
def orPopNode : ExprNode := .logOr (ex (.intConst 0)) (.mk popNode intTy .rvalue default)

/-- `x += (x = 3) || __builtin_popcount(15u)`: `||` skips the builtin
(C17 6.5.14p4), so nothing settles the write as a call's, and the
compound assignment's read conflicts with it. Undefined. -/
theorem popcount_skipped_or_ub (m : Mem) (m' : Mem) (r' : RExpr) :
    Red ctxA (.op orPopNode intTy [.val (.int 3) wrFp]) m (.val (.int 1) wrFpSeq) m ∧
      ¬ Red ctxA (compR 1 wrFpSeq) (memI 3) r' m' :=
  ⟨.logOrL (t := true) rfl, compound_seq_write_ub 1 m' r'⟩

/-- `&y`, `y` the `int` after `x`. -/
def yAddr : Ast.Expr := .mk (.addrOf (ex (.var (.local "y")))) (.mk (.pointer intTy) {} none) .rvalue default

/-- `_Bool`, the type of an overflow-checking builtin and of a comma
whose value it is. -/
def bTy : QualType := .mk (.int .bool) {} none

/-- `__builtin_add_overflow(1, 2, &y)`. -/
def addOvfNode : ExprNode := .builtin (.overflow .add) ⟨[ex (.intConst 1), ex (.intConst 2), yAddr]⟩ "" false

/-- The integer promotion of a `_Bool` operand to `int`, as the frontend
gives the right operand of `y += (y = 3, b)` with `b` a `_Bool` (only
the operand's type matters to the rules). -/
def boolToIntNode : ExprNode := .conv .intPromotion (.mk (.intConst 0) bTy .rvalue default) false false

/-- `x += (x = 3, __builtin_add_overflow(1, 2, &y))` (`Red.overflow`), in
the frontend's shape: the builtin and the comma are `_Bool`, converted
to `int` (`intPromotion`) for the addition. The builtin stores 3 to `y` and returns 0,
settling the comma's first operand as its own; the conversion keeps the
marker, and the compound assignment reads 3 and stores 3. -/
theorem overflow_after_seq_settles (E : EnvSpec) :
    ∃ m₁, Step L2 E log (.expr (compE (.op boolToIntNode intTy [.seqd commaNode bTy wrFpSeq
        (.op addOvfNode bTy [.val (.int 1) [], .val (.int 2) [], .val (.ptr (.blk 0 4)) []])]))
        .discard .stop actA [] (memI 3)) none
      (.expr (compE (.op boolToIntNode intTy [.seqd commaNode bTy wrFpCall (.val (.int 0) [])])) .discard .stop
        actA [] m₁) ∧
    Red ctxA (.seqd commaNode bTy wrFpCall (.val (.int 0) [])) m₁ (.val (.int 0) wrFpCall) m₁ ∧
    Red ctxA (.op boolToIntNode intTy [.val (.int 0) wrFpCall]) m₁ (.val (.int 0) wrFpCall) m₁ ∧
      ∃ fp m', Red ctxA (compR 0 wrFpCall) m₁ (.val (.int 3) fp) m' ∧ HoldsI m' 3 := by
  refine ⟨_, .exprStep (r := .op addOvfNode bTy [.val (.int 1) [], .val (.int 2) [], .val (.ptr (.blk 0 4)) []])
    (noConflict_le1 _ (by decide))
    (by unfold PlugRed; split; exact .kid (i := 1) rfl (.kid (i := 0) rfl (.seqd .here)); exact absurd rfl ‹_›)
    (.overflow (k := .int) (pq := intTy) (c := .int 4 true) (al := 4) (b := 0) (off := 4) rfl rfl rfl
      ?_
      (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 4 4 rfl (Nat.dvd_refl 4) (Nat.dvd_refl 4))) rfl rfl rfl)),
    .valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩), .conv (.int (.inl rfl) rfl rfl), ?_⟩
  · rintro i j f f' hij hf hf' ⟨x, hx, -⟩
    match i, hf with
    | 0, hf | 1, hf | 2, hf => cases hf; cases hx
  · compoundStepAt 3 3

/-- `void *`, `const void *`. -/
def vPtrTy : QualType := .mk (.pointer (.mk .void {} none)) {} none
def cvPtrTy : QualType := .mk (.pointer (.mk .void { const := true } none)) {} none

/-- `__builtin_memcpy(d, s, 0)`, of type `void *`, with `d` and `s`
pointers (only the node matters to the rules). -/
def mc0Expr : Ast.Expr :=
  .mk (.builtin .memcpy ⟨[.mk (.var (.local "d")) vPtrTy .rvalue default, .mk (.var (.local "s")) cvPtrTy .rvalue default,
    ex (.intConst 0)]⟩ "__builtin_memcpy" false) vPtrTy .rvalue default

/-- `(__builtin_memcpy(d, s, 0), 1)`. -/
def mcCommaNode : ExprNode := .comma mc0Expr (ex (.intConst 1))

/-- `x += (x = 3, (__builtin_memcpy(d, s, 0), 1))` with `d` and `s` both
`&x` (`Red.memcpyZero`; the intake admits the copy only with its value
discarded): the copy's step settles the outer comma's first operand as
its own, the inner comma yields 1, and the compound assignment reads 3
and stores 4. The copy of more bytes (`Red.memcpy`) fills its position
by the same `PlugRet`. -/
theorem memcpy_after_seq_compound_ok (E : EnvSpec) :
    Step L2 E log (.expr (compE (.seqd commaNode intTy wrFpSeq (.op mcCommaNode intTy
        [.op mc0Expr.node vPtrTy [.val (.ptr (.blk 0 0)) [], .val (.ptr (.blk 0 0)) [], .val (.int 0) []]])))
        .discard .stop actA [] (memI 3)) none
      (.expr (compE (.seqd commaNode intTy wrFpCall (.op mcCommaNode intTy [.val (.ptr (.blk 0 0)) []])))
        .discard .stop actA [] (memI 3)) ∧
    Red ctxA (.op mcCommaNode intTy [.val (.ptr (.blk 0 0)) []]) (memI 3)
      (.seqd mcCommaNode intTy [] (.src (ex (.intConst 1)))) (memI 3) ∧
    Red ctxA (.src (ex (.intConst 1))) (memI 3) (.val (.int 1) []) (memI 3) ∧
    Red ctxA (.seqd mcCommaNode intTy [] (.val (.int 1) [])) (memI 3) (.val (.int 1) []) (memI 3) ∧
    Red ctxA (.seqd commaNode intTy wrFpCall (.val (.int 1) [])) (memI 3) (.val (.int 1) wrFpCall) (memI 3) ∧
      ∃ fp m', Red ctxA (compR 1 wrFpCall) (memI 3) (.val (.int 4) fp) m' ∧ HoldsI m' 4 := by
  refine ⟨.exprStep
    (r := .op mc0Expr.node vPtrTy [.val (.ptr (.blk 0 0)) [], .val (.ptr (.blk 0 0)) [], .val (.int 0) []])
    (noConflict_le1 _ (by decide))
    (by unfold PlugRed; split; exact .kid (i := 1) rfl (.seqd (.kid (i := 0) rfl .here)); exact absurd rfl ‹_›)
    (.memcpyZero ?_ rfl (.blk ⟨.blk rfl (by decide) (by decide) (by decide), _, rfl, by decide⟩)
      (.blk (.blk rfl (by decide) (by decide) (by decide)))),
    .commaL (k := .val (.ptr (.blk 0 0)) []) rfl, .intConst, .valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩), .valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩), ?_⟩
  · rintro i j f f' hij hf hf' ⟨x, hx, -⟩
    match i, hf with
    | 0, hf | 1, hf | 2, hf => cases hf; cases hx
  · compoundStep 3 4

/-- `__builtin_memcpy(d, s, 4)`. -/
def mc4Expr : Ast.Expr :=
  .mk (.builtin .memcpy ⟨[.mk (.var (.local "d")) vPtrTy .rvalue default, .mk (.var (.local "s")) cvPtrTy .rvalue default,
    ex (.intConst 4)]⟩ "__builtin_memcpy" false) vPtrTy .rvalue default

/-- `(__builtin_memcpy(d, s, 4), 1)`. -/
def mc4CommaNode : ExprNode := .comma mc4Expr (ex (.intConst 1))

/-- `x += (x = 3, (__builtin_memcpy(&y, &x, 4), 1))`, `y` the `int` after
`x` (`Red.memcpy`): the copy's step settles the outer comma's first
operand as its own, and the compound assignment reads 3 and stores 4. -/
theorem memcpy4_after_seq_compound_ok (E : EnvSpec) :
    ∃ m₁, Step L2 E log (.expr (compE (.seqd commaNode intTy wrFpSeq (.op mc4CommaNode intTy
        [.op mc4Expr.node vPtrTy [.val (.ptr (.blk 0 4)) [], .val (.ptr (.blk 0 0)) [], .val (.int 4) []]])))
        .discard .stop actA [] (memI 3)) none
      (.expr (compE (.seqd commaNode intTy wrFpCall (.op mc4CommaNode intTy [.val (.ptr (.blk 0 4)) []])))
        .discard .stop actA [] m₁) ∧
    Step L2 E log (.expr (compE (.seqd commaNode intTy wrFpCall (.op mc4CommaNode intTy [.val (.ptr (.blk 0 4)) []])))
        .discard .stop actA [] m₁) none
      (.expr (compE (.seqd commaNode intTy wrFpCall (.seqd mc4CommaNode intTy [] (.src (ex (.intConst 1))))))
        .discard .stop actA [] m₁) ∧
    Step L2 E log (.expr (compE (.seqd commaNode intTy wrFpCall (.seqd mc4CommaNode intTy [] (.src (ex (.intConst 1))))))
        .discard .stop actA [] m₁) none
      (.expr (compE (.seqd commaNode intTy wrFpCall (.seqd mc4CommaNode intTy [] (.val (.int 1) []))))
        .discard .stop actA [] m₁) ∧
    Step L2 E log (.expr (compE (.seqd commaNode intTy wrFpCall (.seqd mc4CommaNode intTy [] (.val (.int 1) []))))
        .discard .stop actA [] m₁) none
      (.expr (compE (.seqd commaNode intTy wrFpCall (.val (.int 1) []))) .discard .stop actA [] m₁) ∧
    Step L2 E log (.expr (compE (.seqd commaNode intTy wrFpCall (.val (.int 1) []))) .discard .stop actA [] m₁) none
      (.expr (compR 1 wrFpCall) .discard .stop actA [] m₁) ∧
      ∃ fp m', Red ctxA (compR 1 wrFpCall) m₁ (.val (.int 4) fp) m' ∧ HoldsI m' 4 := by
  refine ⟨_, .exprStep
    (r := .op mc4Expr.node vPtrTy [.val (.ptr (.blk 0 4)) [], .val (.ptr (.blk 0 0)) [], .val (.int 4) []])
    (noConflict_le1 _ (by decide))
    (by unfold PlugRed; split; exact .kid (i := 1) rfl (.seqd (.kid (i := 0) rfl .here)); exact absurd rfl ‹_›)
    (.memcpy ?_ (by decide) (.blk rfl (by decide) (by decide) (by decide) (aligned_of _ _ _ 4 1 rfl (Nat.one_dvd _) (Nat.one_dvd _)))
      (.blk rfl (by decide) (by decide) (by decide) (aligned_of _ _ _ 0 1 rfl (Nat.one_dvd _) (Nat.one_dvd _)))
      rfl (by decide) rfl (.inr (.inr (by decide)))),
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 1) rfl (.seqd .here)))
      (.commaL (k := .val (.ptr (.blk 0 4)) []) rfl),
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 1) rfl (.seqd (.seqd .here)))) .intConst,
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 1) rfl (.seqd .here)))
      (.valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩)),
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 1) rfl .here)) (.valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩)),
    ?_⟩
  · rintro i j f f' hij hf hf' ⟨x, hx, -⟩
    match i, hf with
    | 0, hf | 1, hf | 2, hf => cases hf; cases hx
  · compoundStepAt 3 4

/-- `x += (x = 3, __builtin_popcount(15u))`. -/
def popSeqE : RExpr := compE (.seqd commaNode intTy wrFpSeq (.op popNode intTy [.val (.int 15) []]))

/-- The positions of `popSeqE`: itself, `x`'s location, the comma, the
builtin, or its operand; only the builtin's has a redex step, by
`PlugRet` (so the comma is marked). -/
theorem popSeqE_pos {r r' e' : RExpr} (h : Plug popSeqE r r' e') :
    r = popSeqE ∨ r = .loc (.blk 0 0) [] ∨ r = .seqd commaNode intTy wrFpSeq (.op popNode intTy [.val (.int 15) []]) ∨
      r = .op popNode intTy [.val (.int 15) []] ∨ r = .val (.int 15) [] := by
  unfold popSeqE compE at h
  cases h with
  | here => exact .inl rfl
  | kid hk hp =>
    rename_i i _ _
    match i, hk with
    | 0, hk => cases hk; cases hp; exact .inr (.inl rfl)
    | 1, hk =>
      cases hk
      cases hp with
      | here => exact .inr (.inr (.inl rfl))
      | seqd hp =>
        cases hp with
        | here => exact .inr (.inr (.inr (.inl rfl)))
        | kid hk hp =>
          rename_i j _ _
          match j, hk with
          | 0, hk => cases hk; cases hp; exact .inr (.inr (.inr (.inr rfl)))

/-- The same positions, found by `PlugRet` (an atomic step's). -/
theorem popSeqE_posRet {r r' e' : RExpr} (h : PlugRet popSeqE r r' e') :
    r = popSeqE ∨ r = .loc (.blk 0 0) [] ∨ r = .seqd commaNode intTy wrFpSeq (.op popNode intTy [.val (.int 15) []]) ∨
      r = .op popNode intTy [.val (.int 15) []] ∨ r = .val (.int 15) [] := by
  unfold popSeqE compE at h
  cases h with
  | here => exact .inl rfl
  | kid hk hp =>
    rename_i i _ _
    match i, hk with
    | 0, hk => cases hk; cases hp; exact .inr (.inl rfl)
    | 1, hk =>
      cases hk
      cases hp with
      | here => exact .inr (.inr (.inl rfl))
      | seqd hp =>
        cases hp with
        | here => exact .inr (.inr (.inr (.inl rfl)))
        | kid hk hp =>
          rename_i j _ _
          match j, hk with
          | 0, hk => cases hk; cases hp; exact .inr (.inr (.inr (.inr rfl)))

/-- `x += (x = 3, __builtin_popcount(15u))` has no silent step to the
state with the comma's first operand unmarked (the builtin's value by
`Plug`), whatever the redex. -/
theorem popcount_after_seq_no_unmarked_step (E : EnvSpec) (m' : Mem) :
    ¬ Step L2 E log (.expr popSeqE .discard .stop actA [] (memI 3)) none
      (.expr (compE (.seqd commaNode intTy wrFpSeq (.val (.int 4) []))) .discard .stop actA [] m') := by
  intro h
  cases h with
  | exprStep _ hp hr =>
    obtain ⟨e₁, hp₁⟩ := hp.plug
    rcases popSeqE_pos hp₁ with rfl | rfl | rfl | rfl | rfl
    · cases hr with
      | defer _ _ hi => cases hi
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | compoundRead _ _ _ _ hcf =>
        simp [RExpr.earlyOk, earlyOkList, liftThrough, liftSeqd, popNode, vmKids] at hcf
    · cases hr
    · cases hr
    · unfold PlugRed at hp
      split at hp
      rotate_left
      · exact absurd rfl ‹_›
      generalize hE : compE (.seqd commaNode intTy wrFpSeq (.val (.int 4) [])) = e' at hp
      cases hp with
      | kid hk hp =>
        rename_i i _ _
        match i, hk with
        | 0, hk => cases hk; cases hp
        | 1, hk =>
          cases hk
          cases hp with
          | seqd hp => simp [compE, wrFpSeq, Footprint.settleCall] at hE
    · cases hr
  | call _ hc =>
    cases hc <;> rcases popSeqE_pos ‹Plug _ _ _ _› with h | h | h | h | h <;> cases h
  | alloca _ hP hA _ _ => cases hP; exact absurd hA.2 (by simp [unitA])
  | atomic _ hp _ ha => rcases popSeqE_posRet hp with h | h | h | h | h <;> (subst h; cases ha)

/-- `x += (x = 3) + __builtin_popcount(15u)`: as with a call
(`sibling_before_call_ub`), the builtin's value does not settle an
operand of the unsequenced `+` (C17 6.5p2). Undefined. -/
theorem sibling_before_builtin_ub (E : EnvSpec) (m' : Mem) (r' : RExpr) :
    Step L2 E log (.expr (compE (.op plusNode intTy [.val (.int 3) wrFp, .op popNode intTy [.val (.int 15) []]]))
        .discard .stop actA [] (memI 3)) none
      (.expr (compE (.op plusNode intTy [.val (.int 3) wrFp, .val (.int 4) []])) .discard .stop actA [] (memI 3)) ∧
    ¬ Red ctxA (compR 7 wrFp) (memI 3) r' m' :=
  ⟨.exprStep (noConflict_le1 _ (by decide))
    (by unfold PlugRed; split; exact .kid (i := 1) rfl (.kid (i := 1) rfl .here); exact absurd rfl ‹_›)
    (.builtin (by decide)), (sibling_before_call_ub (log := log) E m' r').2⟩

/-- `x += (x = 3, 4)`: the constant's step, not a builtin's, fills its
position by `Plug` (`PlugRed`), so it leaves the comma's first operand
unmarked, and the compound assignment, on the comma's value, has no step
(C17 6.5p2: the write is unsequenced with the read). -/
theorem const_after_seq_ub (E : EnvSpec) (m' : Mem) (r' : RExpr) :
    Step L2 E log (.expr (compE (.seqd commaNode intTy wrFpSeq (.src (ex (.intConst 4))))) .discard .stop actA []
        (memI 3)) none
      (.expr (compE (.seqd commaNode intTy wrFpSeq (.val (.int 4) []))) .discard .stop actA [] (memI 3)) ∧
    Red ctxA (.seqd commaNode intTy wrFpSeq (.val (.int 4) [])) (memI 3) (.val (.int 4) wrFpSeq) (memI 3) ∧
      ¬ Red ctxA (compR 4 wrFpSeq) (memI 3) r' m' :=
  ⟨.exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 1) rfl (.seqd .here))) .intConst,
    .valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩), compound_seq_write_ub 4 m' r'⟩

/-- `x += __builtin_popcount(x = 7)`: the builtin returns 3 like a call
(C17 6.5.2.2p10), settling the write as a call's (`Red.builtin`); the
compound assignment reads 7 and stores 10. -/
theorem builtin_call_compound_ok (m m' : Mem) (r : RExpr) :
    (Red ctxA (.op popNode intTy [.val (.int 7) wrFp]) m r m' → r = .val (.int 3) wrFpCall) ∧
      ∃ fp m', Red ctxA (compR 3 wrFpCall) (memI 7) (.val (.int 10) fp) m' ∧ HoldsI m' 10 := by
  refine ⟨fun h => ?_, ?_⟩
  · cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | builtin hb => rw [show bitBuiltin (.popcount 32) 7 = some 3 by decide] at hb; cases hb; rfl
  · compoundStep 7 10

/-- `a[i] += f(i++)`, with `i` the `int` at block 0 and `a[i]` the one
after it: the read of `i` in the left operand is unsequenced with the
increment in the argument, which the call orders only before its body
(C17 6.5p2, 6.5.2.2p10): undefined, although the call settled the
increment. -/
theorem lhs_read_call_write_ub (m m' : Mem) (r' : RExpr) :
    ¬ Red ctxA (.op compNode intTy [.loc (.blk 0 4) [⟨false, 0, 0, 4, false, false, false, .plain⟩], .val (.int 5) incFpCall]) m r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | compound _ _ hnc => exact hnc.1 0 1 _ _ (by decide) rfl rfl (by unfold Conflict Touch.Same; decide)
  | fcompound _ _ _ _ _ _ ha => cases ha

/-! ### On a pointer -/

/-- A pointer object at block 0 holding `&a[0]`, and the 4-`int` array
`a` at block 1. -/
def ptrMem : Mem :=
  { blocks := fun b => if b = 0 then some { blk0 8 8 (.object true) .unit none false with
        contents := fun i => if i < 8 then .frag (.blk 1 0) i else .int 0 }
      else if b = 1 then some (blk0 16 4 (.object true) .unit none false) else none,
    next := 2, clock := 2, vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `p += (p = q, 1)` with `q` and `p` both `&a[0]`: the write of `p` is
settled by the comma only, so it is unsequenced with the read of `p`
(C17 6.5p2): no step, although the same redex with the write settled by
a call steps (`ptr_call_compound_ok`). -/
theorem ptr_comma_compound_ub (r' : RExpr) (m' : Mem) :
    ¬ Red ctxA (.op ptrCompNode ptrTy [.loc (.blk 0 0) [], .val (.int 1) [⟨true, 0, 0, 8, true, false, false, .plain⟩]]) ptrMem
      r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | ptrCompound _ _ hnc hl =>
    cases hl with
    | mk hr _ _ =>
      cases hr with
      | blk => exact hnc.2 (by unfold Conflict Touch.Same; decide)

/-- `p += f(p = q)` with `q` and `p` both `&a[0]` and `f` returning 1: the
assignment comes before the call, and the compound assignment after it,
so `p` becomes `&a[1]` (`Red.ptrCompound`). -/
theorem ptr_call_compound_ok :
    ∃ fp m', Red ctxA (.op ptrCompNode ptrTy [.loc (.blk 0 0) [], .val (.int 1) [⟨true, 0, 0, 8, true, true, false, .plain⟩]]) ptrMem
      (.val (.ptr (.blk 1 4)) fp) m' := by
  refine ⟨_, _, .ptrCompound (al := 8) (b := 0) (off := 0) (m₁ := ptrMem.commit (.blk 0 0) true)
    (q := .blk 1 0) (q' := .blk 1 4) rfl rfl
    ⟨noConflict_nil_left _, by unfold Conflict Touch.Same; decide⟩
    (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))) rfl
      (.ptrWhole rfl))
    (.blk rfl rfl rfl (by decide) (by decide) (by decide))
    (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))) rfl rfl rfl)
    (by unfold WriteClash Touch.Same; decide)⟩

end VerifiedCC.C.SemTestsCompoundCall
