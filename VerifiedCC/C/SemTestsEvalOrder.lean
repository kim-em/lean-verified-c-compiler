/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsCharMember
import VerifiedCC.C.SemTestsCompoundCall
import VerifiedCC.C.SemTestsR3
import VerifiedCC.C.SemTestsOverflow

/-!
# Deferred stores and early reads (C17 6.5.16p3, 6.5.2.4p2, 6.5.16.2p3)

docs/C-SEMANTICS.md, *Deferred stores and early reads*: the store of an
assignment or of `++`/`--` may be made after the value computation of
the enclosing expression, before the next sequence point (`Red.defer`,
`Red.pendLift`, `Red.pendFire`), and the read of a compound assignment
before the side effects of its right operand (`Red.compoundRead`,
`Red.compoundHeld`). With `union u { int i; char c; } g;` at block 0,
`g.b` its bytes, and `int a[4]` at block 1:

* `g.b[g.i++]`, `g.i` zero, reads `g.b[0]` as 0 with the store pending
  (`order_postfix_old`, as steps of the full expression
  `order_postfix_old_steps`), or as 1 once it is made, by `Red.pendFire` or
  by `Red.incDec` itself (`order_postfix_new`); the pending store is
  lifted out of the designator to the load (`pend_lift_load`), along the
  whole path to the `+` (`pend_lift_path`), and out
  of the comma's last operand (`pend_lift_seqd`), but not out of its
  first, a call's operands or a builtin's (`pend_waits`);
* so `a[g.b[g.i++]]++ + a[0]` and `a[g.b[(g.i = 1) - 1]]++ + a[0]` are
  undefined, in the order that reads 0 (`order_postfix_member_ub`,
  `order_assign_member_ub`), where the `+` finds the conflict
  (`order_postfix_member_conflict_ub`);
* `g.c += (g.i = 2, 1)` may read `g.c` before the store to `g.i`, and
  gives 1 (`order_compound_early`), so `a[g.c += (g.i = 2, 1)]++ + a[1]`
  is undefined (`order_compound_member_ub`); with a call left in the
  right operand the read is given up when the call is ready,
  nor is one made with a builtin left in a later operand of a sequenced operator
  (`seq_rest_call`); a pointer is read early only when copied whole
  (`compound_read_ptr_ints_refused`), and one that would expose an object
  is not made (`compound_read_expose_refused`);
* a held read is given up when a call is ready in the right operand
  (`compound_read_call_drop`); no read is made with a builtin left
  (`compound_read_builtin_refused`), but one may be with a call in an
  arm of `?:` (`compound_read_cond_call`); it makes the compound
  undefined when it would be with the bytes read (`held_placement_ub`,
  `RedUB.held`), or would have no step (`held_no_step_ub`); an early
  read that would fail is undefined (`early_read_dead_ub`);
* with no call left, the held read has its access (`held_read_touch`,
  `heldFoot`), so `(x += v) + (x = 1)` is undefined before `v` is
  read (`held_conflict_at_read`); with a call left it has none
  (`held_foot_call_left`), nor when it meets an access the compound's own
  check exempts (`held_foot_met`), nor with any other access already
  made (`held_foot_late`); after the conflict only undefined behaviour
  follows (`held_conflict_only_ub`); the access is a member's or a
  representation byte's as the lvalue is (`held_foot_repr`);
* a pending store to a dead object is undefined (`pend_fire_dead_ub`),
  and an expression with a pending store is not done, so no full
  expression ends with one (`pend_not_done`, `pend_no_completion`);
* `(x = 1) + add(40, 2)`: `add` may be entered with the store pending,
  `x` still 0 (`order_call_reads_old`), or after it, `x` 1
  (`order_call_reads_new`); neither is undefined. With `x++`'s store
  pending, a read-modify-write's, `add` is not entered
  (`order_call_rmw_blocked`): the store is made first.
-/

namespace VerifiedCC.C.SemTestsEvalOrder

open CFrontend CFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests (T intTy)
open VerifiedCC.C.SemTestsStructs (X ex uTy charTy)
open VerifiedCC.C.SemTestsCharMember (uBlk uMem uMem_low_byte gB1 gMemberC kInt rv)
open VerifiedCC.C.SemTestsCompoundCall (aligned_of exposeInts noConflict_nil_left noConflict_le1)

/-! ### Fixtures -/

/-- `g.i`, the `int` member of `g` (block 0). -/
def gI : Ast.Expr := ex (.member (ex (.var (.global "g")) uTy) 3 0) intTy

/-- The read and the write of `g.i`. -/
def rI : Touch := ⟨false, 0, 0, 4, false, false, false⟩
def wI : Touch := ⟨true, 0, 0, 4, false, false, false⟩

/-- The read of `g.b[0]`, `g.c`, through a member. -/
def rB : Touch := ⟨false, 0, 0, 1, false, false, false⟩

/-- `g.i++` with its designator evaluated. -/
def incNode : ExprNode := .incDec false true gI kInt intTy false
def incR : RExpr := .op incNode intTy [.loc (.blk 0 0) []]

/-- `g.b[_]`'s load, with the designator's footprint `fp`. -/
def loadB (fp : Footprint) : RExpr := .op (.conv .lvalue gB1 false false) intTy [.loc (.blk 0 0) fp]

/-- Integer bytes, decoded. -/
theorem decode_ints {m : Mem} {n : Nat} {bs : List AByte} (l : List (BitVec 8)) (h : bs = l.map .int) :
    Mem.Decode m (.int n true) bs m (.int (intOfBytes true l)) := by
  subst h; exact .int (exposeInts _ l) (by induction l <;> simp_all [Mem.intBytes, Mem.intByte])

/-- `1`'s bytes, stored to `g.i` from `0`. -/
def blk1 : Block := Mem.setBytes (uBlk 0) 0 ((bytesOfInt 4 1).map .int)

/-- The memory after `g.i++`'s store (`Red.incDec`). -/
def incMem : Mem := ((uMem 0).commit (.blk 0 0) true).update 0 blk1

/-- `Red.defer`'s memory: `incMem` with `g.i`'s old bytes back. -/
def deferMem : Mem := incMem.update 0 (Mem.setBytes blk1 0 (Mem.getBytes (uBlk 0) 0 4))

/-- The pending store of `g.i++`: `1`'s bytes, to `g.i`, a
read-modify-write's (`PendStore.rmw`). -/
def st1 : PendStore := ⟨0, 0, Mem.getBytes blk1 0 4, true⟩

/-- The same store, of the assignment `g.i = 1`. -/
def st1a : PendStore := ⟨0, 0, Mem.getBytes blk1 0 4, false⟩

/-- `g.i++` from `0`, its store made (`Red.incDec`). -/
theorem inc_step : Red X incR (uMem 0) (.val (.int 0) [rI, wI]) incMem :=
  .incDec (c := .int 4 true) (al := 4) (kl := .int) (kc := .int) (r := 1) (x := 0) rfl rfl rfl rfl rfl
    (.mk (blk := uBlk 0) (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl
      (decode_ints [0, 0, 0, 0] (by decide)))
    (by decide) (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4)))
      rfl rfl rfl) (by simp [WriteClash])

/-- **`g.i++`'s store, deferred** (`Red.defer`): the value 0, the
footprint with the write, and `g.i`'s old bytes in memory. -/
theorem inc_defer : Red X incR (uMem 0) (.pend st1 (.val (.int 0) [rI, wI])) deferMem :=
  .defer rfl (fun _ h => by cases h) inc_step rfl rfl rfl rfl rfl

/-- **A store through an unresolved ambiguous pointer is not deferred**
(`Red.defer`, `m.commit p true = m`): the step commits the pointer's
choice, which is part of the store, so the store is made at once.
Deferring it would leave the choice made with the old bytes in place, so
an access in between (a callee's, in `(*p = 1) + f()`) would see the old
value of the object chosen. -/
theorem defer_amb_refused (m : Mem) (b₁ b₂ : BlockId) (i : Nat) (h0 : m.ambChoice i = none) (st : PendStore)
    (r' : RExpr) (m' : Mem) : ¬ Red X (.op incNode intTy [.loc (.amb b₁ b₂ i) []]) m (.pend st r') m' := by
  intro h
  cases h with
  | defer _ _ _ _ _ _ _ hc =>
    have := congrArg (fun m : Mem => m.ambChoice i) hc
    simp [Mem.commit, h0] at this
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)

/-- `g.b[0]` reads `k` where block 0's first byte is `k`. -/
theorem load_b0 {m : Mem} {blk : Block} (k : BitVec 8) (fp : Footprint) (hb : m.blocks 0 = some blk)
    (hr : m.Resolve (m.norm (.blk 0 0)) 1 1 0 0) (hk : Mem.getBytes blk 0 1 = [.int k])
    (hw : ¬ WriteClash fp rB) :
    Red X (loadB fp) m (.val (.int (intOfBytes true [k])) (fp ++ [rB])) (m.commit (.blk 0 0) true) :=
  .load (c := .int 1 true) (al := 1) rfl rfl (.mk hr hb (decode_ints [k] hk)) hw

/-! ### Postfix `++`: the read before or after the store -/

/-- **`g.b[g.i++]` reads 0**: with `g.i++`'s store deferred, the load of
`g.b[0]` (its designator's footprint carrying the write) reads `g.i`'s
old low byte; the store is made afterwards (`Red.pendFire`). -/
theorem order_postfix_old :
    Red X incR (uMem 0) (.pend st1 (.val (.int 0) [rI, wI])) deferMem ∧
      Red X (loadB [rI, wI]) deferMem (.val (.int 0) [rI, wI, rB]) (deferMem.commit (.blk 0 0) true) ∧
      ∃ m', Red X (.pend st1 (.val (.int 0) [rI, wI, rB])) (deferMem.commit (.blk 0 0) true)
        (.val (.int 0) [rI, wI, rB]) m' :=
  ⟨inc_defer, load_b0 0 _ rfl (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) (by decide)
      (by unfold WriteClash Touch.Same; decide),
    ⟨_, .pendFire rfl rfl⟩⟩

/-- **`g.b[g.i++]` reads 1**: with the store made first, by
`Red.pendFire` or by `Red.incDec` itself, the load reads `g.i`'s new low
byte. -/
theorem order_postfix_new :
    (∃ m', Red X (.pend st1 (.val (.int 0) [rI, wI])) deferMem (.val (.int 0) [rI, wI]) m' ∧
      ∃ m'', Red X (loadB [rI, wI]) m' (.val (.int 1) [rI, wI, rB]) m'') ∧
    ∃ m'', Red X (loadB [rI, wI]) incMem (.val (.int 1) [rI, wI, rB]) m'' :=
  ⟨⟨_, .pendFire rfl rfl, _, load_b0 1 _ rfl (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) (by decide)
      (by unfold WriteClash Touch.Same; decide)⟩,
    _, load_b0 1 _ rfl (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) (by decide)
      (by unfold WriteClash Touch.Same; decide)⟩

/-- **The pending store is lifted to the load** (`Red.pendLift`): the
load of `g.b[g.i++]` with its designator's store pending waits (its
operand is no `.loc`), and the store is lifted out of it. -/
theorem pend_lift_load :
    Red X (.op (.conv .lvalue gB1 false false) intTy [.pend st1 (.loc (.blk 0 0) [rI, wI])]) deferMem
      (.pend st1 (loadB [rI, wI])) deferMem :=
  .pendLift (i := 0) rfl rfl

/-- No conflict in an expression whose nodes have one operand each. -/
theorem noConflict_load_pend (st : PendStore) (fp : Footprint) :
    ¬ ExprConflict (.op (.conv .lvalue gB1 false false) intTy [.pend st (.loc (.blk 0 0) fp)]) ∧
      ¬ ExprConflict (.pend st (loadB fp)) ∧ ¬ ExprConflict (.pend st (.val (.int 0) (fp ++ [rB]))) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨_, _, _, _, _, hp, i, j, _, _, hij, hi, hj, -⟩
  · cases hp with
    | here => rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all
    | @kid _ _ _ i' _ _ _ _ hk hp =>
      rcases i' with _ | i' <;> simp at hk
      subst hk; cases hp with | pend hp => cases hp
  · cases hp with
    | pend hp => cases hp with
      | here => rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all
      | @kid _ _ _ i' _ _ _ _ hk hp =>
        rcases i' with _ | i' <;> simp at hk
        subst hk; cases hp
  · cases hp with | pend hp => cases hp

/-- **The postfix order, as steps of the full expression** (`Step.exprStep`):
`g.b[g.i++]`'s load with the designator's store pending lifts the store
(`pend_lift_load`), reads `g.b[0]` as 0 under it (`Plug.pend`), and
then makes the store (`Red.pendFire`). -/
theorem order_postfix_old_steps (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step X.L E log (.expr (.op (.conv .lvalue gB1 false false) intTy [.pend st1 (.loc (.blk 0 0) [rI, wI])]) c k
        X.act stk deferMem) none (.expr (.pend st1 (loadB [rI, wI])) c k X.act stk deferMem) ∧
      Step X.L E log (.expr (.pend st1 (loadB [rI, wI])) c k X.act stk deferMem) none
        (.expr (.pend st1 (.val (.int 0) [rI, wI, rB])) c k X.act stk (deferMem.commit (.blk 0 0) true)) ∧
      ∃ m', Step X.L E log (.expr (.pend st1 (.val (.int 0) [rI, wI, rB])) c k X.act stk
        (deferMem.commit (.blk 0 0) true)) none (.expr (.val (.int 0) [rI, wI, rB]) c k X.act stk m') := by
  obtain ⟨h₁, h₂, h₃⟩ := noConflict_load_pend st1 [rI, wI]
  refine ⟨.exprStep h₁ (PlugRed.of_plug rfl .here) pend_lift_load,
    .exprStep h₂ (PlugRed.of_plug rfl (.pend .here)) (order_postfix_old.2.1), ?_⟩
  obtain ⟨m', hf⟩ := order_postfix_old.2.2
  exact ⟨m', .exprStep h₃ (PlugRed.of_plug rfl .here) hf⟩

/-- `a[k]++ + a[0]`'s or `a[k]++ + a[1]`'s two operands, `int a[4]` at
block 1: the increment's accesses of `a[k]` after `fp`, and the read of
`a[j]`. -/
def incA (fp : Footprint) (k : Nat) : Footprint :=
  fp ++ [⟨false, 1, 4 * k, 4, false, false, false⟩, ⟨true, 1, 4 * k, 4, false, false, false⟩]
def readA (j : Nat) : Footprint := [⟨false, 1, 4 * j, 4, false, false, false⟩]

/-- **`a[g.b[g.i++]]++ + a[0]` is undefined** (C17 6.5p2): in the order
of `order_postfix_old`, `g.b[0]` reads 0, the increment is of `a[0]`,
unsequenced with the read of `a[0]`: the operands' footprints conflict
(`Step.exprConflictUB`). In the order of `order_postfix_new` they do
not. -/
theorem order_postfix_member_ub :
    Conflict (incA [rI, wI, rB] 0) (readA 0) ∧ ¬ Conflict (incA [rI, wI, rB] 1) (readA 0) := by
  unfold incA readA Conflict Touch.Same rI wI rB; decide

/-- **The pending store is lifted along the whole path** to the load and
past it (`Red.pendLift`, `liftThrough`): out of `g.b + _`'s index (its
pointer arithmetic), `*_`, the load of `a[_]`'s index, `a[_]++`'s
designator and the `+`, so it may still be pending when `g.b[_]` is
read, and the read of `a[0]` and the increment of `a[k]` meet at the
`+`. -/
theorem pend_lift_path (k₀ k₁ : RExpr) (m : Mem) :
    Red X (.op (.ptrAdd (rv (.intConst 0) intTy) (rv (.intConst 0) intTy) 1 false) intTy [k₀, .pend st1 k₁]) m
      (.pend st1 (.op (.ptrAdd (rv (.intConst 0) intTy) (rv (.intConst 0) intTy) 1 false) intTy [k₀, k₁])) m ∧
    Red X (.op (.deref (rv (.intConst 0) intTy) false) intTy [.pend st1 k₁]) m
      (.pend st1 (.op (.deref (rv (.intConst 0) intTy) false) intTy [k₁])) m ∧
    Red X (.op incNode intTy [.pend st1 k₁]) m (.pend st1 (.op incNode intTy [k₁])) m ∧
    Red X (.op SemTests.plusNode intTy [.pend st1 k₁, k₀]) m (.pend st1 (.op SemTests.plusNode intTy [k₁, k₀])) m :=
  ⟨.pendLift (i := 1) rfl rfl, .pendLift (i := 0) rfl rfl, .pendLift (i := 0) rfl rfl, .pendLift (i := 0) rfl rfl⟩

/-- **...and the conflict is found** (`Step.exprConflictUB`): at the `+`,
the increment of `a[0]` (after `g.b[0]` read 0) and the read of `a[0]`
are unsequenced, whatever the values. -/
theorem order_postfix_member_conflict_ub (E : EnvSpec) (log : List Event) (v₁ v₂ : Val) (c : ExprCont)
    (k : Cont) (a : Act) (stk : List Frame) (m : Mem) :
    Step SemTests.L2 E log (.expr (.op SemTests.plusNode intTy [.val v₁ (incA [rI, wI, rB] 0), .val v₂ (readA 0)])
      c k a stk m) none .wrong :=
  .exprConflictUB (r' := .hole []) .here ⟨0, 1, _, _, by decide, rfl, rfl, by
    simp only [RExpr.touched]; unfold incA readA Conflict Touch.Same rI wI rB; decide⟩

/-- `g.i = 1` with its operands evaluated. -/
def asgR : RExpr := .op (.assign gI (rv (.intConst 1) intTy)) intTy [.loc (.blk 0 0) [], .val (.int 1) []]

/-- `g.i = 1`'s step from `g.i` zero (`Red.assign`), its store made. -/
theorem asg_step : Red X asgR (uMem 0) (.val (.int 1) [wI]) incMem :=
  .assign (c := .int 4 true) (al := 4) rfl rfl (noConflict_nil_left _)
    (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl rfl rfl)
    (by simp [WriteClash])

/-- **`a[g.b[(g.i = 1) - 1]]++ + a[0]` is undefined**: the store of the
assignment is deferred as `g.i++`'s is (`Red.defer`), the same bytes put
back, so `g.b[0]` reads 0 in `deferMem`, and the increment of `a[0]`
conflicts with the read of `a[0]`. -/
theorem order_assign_member_ub :
    Red X asgR (uMem 0) (.pend st1a (.val (.int 1) [wI])) deferMem ∧
      Red X (loadB [wI]) deferMem (.val (.int 0) [wI, rB]) (deferMem.commit (.blk 0 0) true) ∧
      Conflict (incA [wI, rB] 0) (readA 0) := by
  exact ⟨.defer rfl (fun _ h => by cases h) asg_step rfl rfl rfl rfl rfl,
    load_b0 0 _ rfl (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) (by decide)
      (by unfold WriteClash Touch.Same; decide),
    by unfold incA readA Conflict Touch.Same wI rB; decide⟩

/-! ### Compound assignment: the read before the right operand's store -/

/-- `g.c += _`, `g.c` the `char` member of `g`. -/
def cN : ExprNode := .compoundAssign .add kInt gMemberC (rv (.intConst 1) intTy) intTy .intPromotion .assign false

/-- `(g.i = 2, 1)`, unevaluated. -/
def rhsE : Ast.Expr :=
  rv (.comma (rv (.assign gI (rv (.intConst 2) intTy)) intTy) (rv (.intConst 1) intTy)) intTy

/-- The settled write of `g.i = 2` (the comma's sequence point), and
`g.c`'s write. -/
def wIs : Touch := ⟨true, 0, 0, 4, true, false, false⟩
def wB : Touch := ⟨true, 0, 0, 1, false, false, false⟩

/-- `g.c`'s byte read early, with `g.i` zero. -/
def heldB : List AByte := Mem.getBytes (uBlk 0) 0 1

/-- The memory after the compound's step on the held byte. -/
def heldM : Mem :=
  (((uMem 2).update 0 (Mem.setBytes (uBlk 2) 0 heldB)).commit (.blk 0 0) true).update 0
    (Mem.setBytes (Mem.setBytes (uBlk 2) 0 heldB) 0 ((bytesOfInt 1 1).map .int))

/-- The compound's step on the held byte (`g.c` 0), with `g.i` 2. -/
theorem cN_held_inner :
    Red X (.op cN charTy [.loc (.blk 0 0) [], .val (.int 1) [wIs]])
      ((uMem 2).update 0 (Mem.setBytes (uBlk 2) 0 heldB)) (.val (.int 1) [wIs, rB, wB]) heldM :=
  .compound (c := .int 1 true) (al := 1) (s := true) (w := 32) rfl rfl
    ⟨noConflict_nil_left _, by unfold Conflict Touch.Same; decide⟩
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (decode_ints [0] (by decide)))
    (.int (.inl rfl) rfl rfl) rfl rfl (.int (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl rfl rfl)
    (by unfold WriteClash Touch.Same; decide)

theorem cN_held_step (fh : Footprint) :
    Red X (.op cN charTy [.loc (.blk 0 0) [], .val (.int 1) [wIs], .val (.agg heldB) fh]) (uMem 2)
      (.val (.int 1) [wIs, rB, wB]) heldM :=
  .compoundHeld rfl rfl (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl cN_held_inner

/-- **`g.c += (g.i = 2, 1)` gives 1**: before its right operand is
evaluated, the compound reads `g.c` (0) and holds the byte
(`Red.compoundRead`); once the right operand is a value, after its store
made `g.i` 2, the compound's step is that on the held byte
(`Red.compoundHeld`): `0 + 1`. Read after the store it gives 3
(`SemTestsCharMember.compound_member_over_wide_step`'s shape). -/
theorem order_compound_early :
    Red X (.op cN charTy [.loc (.blk 0 0) [], .src rhsE]) (uMem 0)
      (.op cN charTy [.loc (.blk 0 0) [], .src rhsE, .val (.agg heldB) [rB]]) (uMem 0) ∧
    ∃ m', Red X (.op cN charTy [.loc (.blk 0 0) [], .val (.int 1) [wIs], .val (.agg heldB) [rB]]) (uMem 2)
      (.val (.int 1) [wIs, rB, wB]) m' :=
  ⟨by
    rw [show [rB] = heldFoot ⟨false, 0, 0, 1, false, false, lvRepr gMemberC⟩ [] (.src rhsE) by decide]
    exact .compoundRead rfl rfl rfl rfl rfl (fun ⟨_, _, _, _, _, _, _, hp, _⟩ => by cases hp)
      (uMem_low_byte 0 0 (by decide) (by decide)) rfl rfl rfl, _, cN_held_step _⟩

/-- **...and its store may be deferred** (`Red.defer` of the step on the
held byte): the value is 1, from the byte read early, while the object
keeps the byte it holds now, 2 (`g.i = 2`'s), not the byte read, until
`Red.pendFire` writes the pending 1. -/
theorem order_compound_early_defer :
    ∃ st m₂ blk, Red X (.op cN charTy [.loc (.blk 0 0) [], .val (.int 1) [wIs], .val (.agg heldB) [rB]]) (uMem 2)
        (.pend st (.val (.int 1) [wIs, rB, wB])) m₂ ∧
      m₂.blocks 0 = some blk ∧ Mem.getBytes blk 0 1 = [.int 2] ∧ st.bytes = [.int 1] :=
  ⟨_, _, _, .defer rfl (fun _ h => by cases h) (cN_held_step _) rfl rfl rfl rfl rfl, rfl, by decide, by decide⟩

/-- **`a[g.c += (g.i = 2, 1)]++ + a[1]` is undefined** (C17 6.5p2): in
the order of `order_compound_early` the increment is of `a[1]`,
unsequenced with the read of `a[1]`. Read after the store, `g.c` is 3
and they do not conflict. -/
theorem order_compound_member_ub :
    Conflict (incA [wIs, rB, wB] 1) (readA 1) ∧ ¬ Conflict (incA [wIs, rB, wB] 3) (readA 1) := by
  unfold incA readA Conflict Touch.Same wIs rB wB; decide

/-- `add(40, 2)` with its operands evaluated: a call ready. -/
def readyAdd : RExpr :=
  .op SemTestsR1.callNodeI intTy [.val (.ptr (.blk 2 0)) [], .val (.int 40) [], .val (.int 2) []]

theorem readyAdd_ready : CallReadyIn readyAdd :=
  ⟨_, _, _, _, _, .hole [], .hole [], .here, by simp [RExpr.done]⟩

/-- **The read comes after a call in the right operand that is made**
(C17 6.5.16.2p3, 6.5.2.2p10): `g.c += add(40, 2)` may read `g.c` before
`add`'s operands are evaluated (`RExpr.earlyOk true`), but when the call
is ready the held read is given up (`Red.compoundDrop`), and none is
made while it is ready (`Red.compoundRead` needs no `CallReadyIn`), so
the two do not alternate. A failing early read is undefined only with
no call left (`RExpr.earlyOk false`, `RedUB.earlyRead`). A held read is
a read-modify-write in progress (`RExpr.rmwOpen`): no call starts until
it is given up or the compound steps. -/
theorem compound_read_call_drop (m m' : Mem) (x : Val) (fh : Footprint) :
    RExpr.earlyOk true (.src (rv SemTestsR1.callNodeI intTy)) = true ∧
      RExpr.earlyOk false (.src (rv SemTestsR1.callNodeI intTy)) = false ∧
    Red X (.op cN charTy [.loc (.blk 0 0) [], readyAdd, .val (.agg heldB) []]) m
      (.op cN charTy [.loc (.blk 0 0) [], readyAdd]) m ∧
    RExpr.rmwOpen (.op cN charTy [.loc (.blk 0 0) [], readyAdd, .val (.agg heldB) []]) = true ∧
    ¬ Red X (.op cN charTy [.loc (.blk 0 0) [], readyAdd]) m
      (.op cN charTy [.loc (.blk 0 0) [], readyAdd, .val x fh]) m' := by
  refine ⟨rfl, rfl, .compoundDrop rfl readyAdd_ready, rfl, fun h => ?_⟩
  cases h with
  | compoundRead _ _ _ _ _ hnr => exact hnr readyAdd_ready

/-- **Nor while a builtin is left**: `g.c += __builtin_popcount(x)`
reads after the builtin, which acts as a callee (`RExpr.earlyOk`). -/
theorem compound_read_builtin_refused (x : Val) (fh : Footprint) (m' : Mem) :
    ¬ Red X (.op cN charTy [.loc (.blk 0 0) [], .src (rv SemTestsCompoundCall.popNode intTy)]) (uMem 0)
        (.op cN charTy [.loc (.blk 0 0) [], .src (rv SemTestsCompoundCall.popNode intTy), .val x fh]) m' := by
  intro h
  cases h with
  | compoundRead _ _ _ _ hcf => cases hcf

/-- **A call in an arm of `?:` does not hold the read back**:
`g.c += ((g.i = 2, 0) ? add(40, 2) : 1)` may read `g.c` before the
condition's store, the arm with the call not taken. -/
theorem compound_read_cond_call :
    RExpr.earlyOk true (.src (rv (.cond (rv (.comma (rv (.assign gI (rv (.intConst 2) intTy)) intTy)
      (rv (.intConst 0) intTy)) intTy) (rv SemTestsR1.callNodeI intTy) (rv (.intConst 1) intTy)) intTy)) = true :=
  rfl

/-- `int *p` at block 0, its bytes integer zeros (`p`'s value an
integer converted, not a pointer copied whole), and `p += _`. -/
def ptrTy : QualType := .mk (.pointer intTy) {} none
def pMem : Mem := SemTests.mem1 (SemTests.blk0 8 8 (.object true) .unit none false)
def pN : ExprNode := .ptrCompoundAssign (ex (.var (.global "p")) ptrTy) (rv (.intConst 1) intTy) 4 false

/-- **A pointer whose bytes are an integer's is not read early**
(`Red.compoundRead`, `heldBytes`): `p`'s bytes, read as a pointer, are
an integer's, whose conversion to a pointer depends on the memory when
it is made (the objects exposed, the placement it reveals, the ambiguity
identifier it takes), so `p += (g.i = 2, 1)` reads `p` when the compound
steps. A pointer copied whole is held as its bytes, which decode to it
whatever the memory. -/
theorem compound_read_ptr_ints_refused (r : RExpr) (bs : List AByte) (fh : Footprint) (m' : Mem) (b : BlockId) :
    ¬ Red X (.op pN ptrTy [.loc (.blk 0 0) [], r]) pMem
      (.op pN ptrTy [.loc (.blk 0 0) [], r, .val (.agg bs) fh]) m' ∧
    heldBytes .ptr ((List.range 8).map fun i => .frag (.blk b 0) i) =
      some ((List.range 8).map fun i => .frag (.blk b 0) i) := by
  refine ⟨fun h => ?_, by simp [heldBytes, Mem.wholePtr, List.range, List.range.loop]⟩
  cases h with
  | compoundRead hl _ ha _ _ _ _ _ hb hh =>
    simp only [compoundLhs, pN, Option.some.injEq] at hl; subst hl
    have : accessOf X.L.target (ex (.var (.global "p")) ptrTy).ty = some (.ptr, 8) := rfl
    rw [this] at ha; cases ha
    simp only [pMem, SemTests.mem1] at hb
    split at hb
    · cases hb; simp [heldBytes, Mem.wholePtr, Mem.getBytes, SemTests.blk0, Chunk.size, List.range, List.range.loop] at hh
    · cases hb

/-- **A compound literal does not hold the read back**: `g.c += (g.i = 2,
(int){1})` may read `g.c` before the store to `g.i`, as with `1`; its
initialisers are looked into (`initEarlyOk`). -/
theorem compound_read_lit :
    RExpr.earlyOk true (.src (rv (.comma (rv (.assign gI (rv (.intConst 2) intTy)) intTy)
      (rv (.compoundLit "t" #[.store #[] (rv (.intConst 1) intTy)]) intTy)) intTy)) = true ∧
    RExpr.earlyOk true (.src (rv (.compoundLit "t" #[.store #[] (rv SemTestsCompoundCall.popNode intTy)]) intTy)) = false :=
  ⟨rfl, rfl⟩

/-- **A held initialiser is not looked into** (`litSlotsEarlyOk`): in
`(struct t){add(40, 2), 1}` with its first initialiser evaluated, the call
is done, so a read held over the literal need not wait for it, while with
both slots open the call is left. -/
theorem compound_read_lit_held :
    RExpr.earlyOk false (.op (.compoundLit "t" #[.store #[] (rv SemTestsR1.callNodeI intTy),
        .store #[] (rv (.intConst 1) intTy)]) intTy
      [.val (.int 0) [], .val (.int 42) [], litOpen "t" intTy]) = true ∧
    RExpr.earlyOk false (.op (.compoundLit "t" #[.store #[] (rv SemTestsR1.callNodeI intTy),
        .store #[] (rv (.intConst 1) intTy)]) intTy
      [.val (.int 0) [], litOpen "t" intTy, litOpen "t" intTy]) = false :=
  ⟨rfl, rfl⟩

/-- **Nor with a builtin left in a later operand of a sequenced
operator** (`seqRestEarlyOk`): `(0, __builtin_popcount(x))` with its
first operand evaluated has a builtin left, so `g.c += (0,
__builtin_popcount(x))` reads `g.c` after it; `(0, 1)` has none; and
`(0, add(40, 2))` a call, so a failing early read is not undefined. -/
theorem seq_rest_call :
    RExpr.earlyOk true (.op (.comma (rv (.intConst 0) intTy) (rv SemTestsCompoundCall.popNode intTy)) intTy
      [.val (.int 0) []]) = false ∧
    RExpr.earlyOk true (.op (.comma (rv (.intConst 0) intTy) (rv (.intConst 1) intTy)) intTy
      [.val (.int 0) []]) = true ∧
    RExpr.earlyOk false (.op (.comma (rv (.intConst 0) intTy) (rv SemTestsR1.callNodeI intTy)) intTy
      [.val (.int 0) []]) = false :=
  ⟨rfl, rfl, rfl⟩

/-- `*q += _`, `q` a `char *` pointing to `g`. -/
def dN : ExprNode := .compoundAssign .add kInt SemTestsCharMember.derefQ (rv (.intConst 1) intTy) intTy .intPromotion
  .assign false

/-- `*q += _` with `g.i`'s write in its right operand has no step, in any
memory: the compound's read of the byte conflicts with the write
(`SemTestsCharMember.compound_repr_over_wide_ub`). -/
theorem dN_no_step (m : Mem) : ∀ r' m', ¬ Red X (.op dN charTy [.loc (.blk 0 0) [], .val (.int 1) [wIs]]) m r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_)
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | compound _ hacc hnc hl =>
    have : accessOf X.L.target SemTestsCharMember.derefQ.ty = some (.int 1 true, 1) := rfl
    rw [this] at hacc; cases hacc
    cases hl with
    | mk hr =>
      cases hr with
      | blk => exact hnc.2 (by unfold Conflict Touch.Same wIs; decide)
  | fcompound _ _ _ _ _ hk => simp [kInt, arithFltOf] at hk

/-- **A held read whose compound would have no step is undefined**
(`Step.exprUB`): `*q += (g.i = 2, 1)` with `g.c` read early. With the
bytes read put back the compound has no step (`dN_no_step`), so neither
has the node with its read held (`Red.compoundHeld`), which is of the
slice: the order with the earlier read is undefined. -/
theorem held_no_step_ub (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) (fh : Footprint) :
    Step X.L E log (.expr (.op dN charTy [.loc (.blk 0 0) [], .val (.int 1) [wIs], .val (.agg heldB) fh]) c k X.act
      stk (uMem 2)) none .wrong := by
  have hno : ∀ r' m', Red X (.op dN charTy [.loc (.blk 0 0) [], .val (.int 1) [wIs], .val (.agg heldB) fh]) (uMem 2)
      r' m' → (∀ st e, r' ≠ .pend st e) → False := by
    intro r' m' h hnp
    cases h with
    | compoundHeld _ _ _ _ h₂ => exact dN_no_step _ _ _ h₂
    | compoundDrop _ hr => obtain ⟨_, _, _, _, _, _, _, hp, _⟩ := hr; cases hp
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | defer => exact hnp _ _ rfl
  refine .exprUB (r' := .val (.int 0) []) .here ⟨by simp [RExpr.done], by simp only [NodeInSlice, dN]; exact ⟨rfl, rfl, Or.inl ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩⟩ ?_
  rintro ⟨r', m', h⟩
  by_cases hp : ∃ st e, r' = .pend st e
  · cases h with
    | defer _ _ hi => exact hno _ _ hi (fun _ _ h => by cases h)
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | _ => obtain ⟨_, _, hp⟩ := hp; first | cases hp | (split at hp <;> cases hp)
  · exact hno _ _ h fun st e he => hp ⟨st, e, he⟩

/-- `g` dead. -/
def deadU : Mem := (uMem 0).update 0 { uBlk 0 with alive := false }

/-- **An early read that would fail is undefined** (`RedUB.earlyRead`):
`g.c += (g.i = 2, 1)` with `g` dead. Before the right operand is
evaluated the compound may read `g.c` (6.5.16.2p3), and that read has
no result. -/
theorem early_read_dead_ub : RedUB X (.op cN charTy [.loc (.blk 0 0) [], .src rhsE]) deadU := by
  refine .earlyRead (c := .int 1 true) (al := 1) rfl rfl rfl (by simp only [NodeInSlice, cN]; exact ⟨rfl, rfl, Or.inl ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩) rfl rfl
    .refl ?_
  rintro ⟨_, _, _, _, hl⟩
  cases hl with | mk hr =>
  cases hr with
  | blk hb ha => cases hb; exact absurd ha (by decide)

/-- A `_Bool` lvalue at `g`'s first byte (`u.b` of a `union { int i;
_Bool b; }`: the node's type, not the member table, gives the access),
`u.b += (u.i = 1, 0)`, and the right operand unevaluated. -/
def gBool : Ast.Expr := ex (.member (ex (.var (.global "g")) uTy) 3 1) (.mk (.int .bool) {} none)
def bN : ExprNode := .compoundAssign .add kInt gBool (rv (.intConst 0) intTy) intTy .intPromotion .assign false
def rhsB : Ast.Expr :=
  rv (.comma (rv (.assign gI (rv (.intConst 1) intTy)) intTy) (rv (.intConst 0) intTy)) intTy

/-- **An early read undefined where the late one is not**
(`RedUB.earlyRead`): with `u.i` 2, `u.b += (u.i = 1, 0)` may read `u.b`
before the store to `u.i`, and that read sees the byte 2, no `_Bool`
value (6.2.6.1p5): undefined in that order. After the store the byte is
1, a `_Bool` value, so the late read has a result. -/
theorem early_read_order_ub :
    RedUB X (.op bN (.mk (.int .bool) {} none) [.loc (.blk 0 0) [], .src rhsB]) (uMem 2) ∧
      Mem.Load (uMem 1) .bool 1 (.blk 0 0) 0 0 (uMem 1) (.int 1) := by
  refine ⟨.earlyRead (c := .bool) (al := 1) rfl rfl rfl
    (by simp only [NodeInSlice, bN]; exact ⟨rfl, rfl, Or.inl ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩) rfl rfl .refl ?_, ?_⟩
  · rintro ⟨_, _, _, _, hl⟩
    cases hl with
    | mk hr hb hd =>
      cases hr with
      | blk hb' =>
        simp [uMem, SemTests.mem1, Mem.update] at hb hb'
        subst hb'; subst hb
        rw [show Mem.getBytes (uBlk 2) 0 Chunk.bool.size = [.int 2] from rfl] at hd
        cases hd with
        | bool _ hi hv =>
          simp [Mem.intBytes, Mem.intByte] at hi
          subst hi; exact absurd hv (by decide)
        | indet _ _ _ hi => simp [Mem.intBytes, Mem.intByte] at hi
  · refine .mk (blk := uBlk 1) (.blk rfl rfl rfl (by show 0 + 1 ≤ 4; decide) (fun _ _ => Nat.mod_one _)) rfl ?_
    rw [show Mem.getBytes (uBlk 1) 0 Chunk.bool.size = [.int 1] from rfl]
    exact .bool (v := 1) (.other (fun _ _ h => nomatch h) .nil) rfl (by decide)

/-! ### Where a pending store waits, and its end -/

/-- **A store pending in a call's argument, a builtin's operand or the
comma's first operand waits** (C17 6.5.2.2p10, 5.1.2.3p3): it is not
lifted out (`liftThrough`), the node has no step, and it is no redex of
the slice (an operand is not done), so not undefined either. The call is
not entered (`CallStep.internal` takes values). Out of the comma's last
operand it is lifted (`pend_lift_seqd`). -/
theorem pend_waits (st : PendStore) (m : Mem) :
    (¬ ∃ r' m', Red X (.op SemTestsR1.callNodeI intTy [.val (.ptr (.blk 2 0)) [], .pend st (.val (.int 40) []),
        .val (.int 2) []]) m r' m') ∧
      ¬ RedInSlice T (.op SemTestsR1.callNodeI intTy [.val (.ptr (.blk 2 0)) [], .pend st (.val (.int 40) []),
        .val (.int 2) []]) ∧
    (¬ ∃ r' m', Red X (.op SemTestsCompoundCall.popNode intTy [.pend st (.val (.int 15) [])]) m r' m') ∧
      ¬ RedInSlice T (.op SemTestsCompoundCall.popNode intTy [.pend st (.val (.int 15) [])]) ∧
    (¬ ∃ r' m', Red X (.op SemTestsCompoundCall.commaNode intTy [.pend st (.val (.int 1) [])]) m r' m') ∧
      ¬ RedInSlice T (.op SemTestsCompoundCall.commaNode intTy [.pend st (.val (.int 1) [])]) := by
  refine ⟨?_, fun h => ?_, ?_, fun h => ?_, ?_, fun h => ?_⟩
  · rintro ⟨_, _, h⟩; cases h <;> simp_all [liftThrough, SemTestsR1.callNodeI]
  · simpa [RExpr.done] using h.1 (.pend st (.val (.int 40) [])) (by simp)
  · rintro ⟨_, _, h⟩; cases h <;> simp_all [liftThrough, SemTestsCompoundCall.popNode]
  · simpa [RExpr.done] using h.1 (.pend st (.val (.int 15) [])) (by simp)
  · rintro ⟨_, _, h⟩; cases h <;> simp_all [RExpr.done, liftThrough, SemTestsCompoundCall.commaNode]
  · simpa [RExpr.done] using h.1 (.pend st (.val (.int 1) [])) (by simp)

/-- **Out of the comma's last operand the store is lifted**
(`Red.pendLiftSeqd`): no sequence point follows it. -/
theorem pend_lift_seqd (st : PendStore) (m : Mem) :
    Red X (.seqd SemTestsCompoundCall.commaNode intTy [] (.pend st (.val (.int 1) []))) m
      (.pend st (.seqd SemTestsCompoundCall.commaNode intTy [] (.val (.int 1) []))) m :=
  .pendLiftSeqd rfl

/-- **An expression with a pending store is not done**: no full
expression, call operand or sequenced operator's first operand is taken
until the store is made. -/
theorem pend_not_done (st : PendStore) (e : RExpr) : (RExpr.pend st e).done = none := rfl

/-- `g` dead (a callee freed it, say). -/
def deadMem : Mem := (uMem 0).update 0 { uBlk 0 with alive := false }

/-- **A store pending to a dead object is undefined** (C17 6.2.4p2): the
pending store is a redex of the slice (`RedInSlice`) with no step
(`Red.pendFire` needs the object alive), so `Step.exprUB`. -/
theorem pend_fire_dead_ub (e : RExpr) :
    RedInSlice T (.pend st1 e) ∧ ¬ ∃ r' m', Red X (.pend st1 e) deadMem r' m' := by
  refine ⟨trivial, ?_⟩
  rintro ⟨_, _, h⟩
  cases h with
  | pendFire hb ha => cases hb; cases ha

/-! ### A call in another operand: `(x = 1) + add(40, 2)`, `x++ + add(40, 2)` -/

section Call
open VerifiedCC.C.SemTests (L2 actA addBody plusNode blk0)
open VerifiedCC.C.SemTestsR1 (Small small_alloc small_consistent small_store addFn parBlk callNodeI addTyI)

-- The trace before a step: the tests hold after any.
variable (log : List Event)

/-- `x`, the `int` at block 0 (`SemTestsCompoundCall.memI`'s object)
holding `v`, and `add` at block 2. -/
def xB (v : BitVec 8) : Block :=
  { blk0 8 4 (.object true) .unit none false with contents := fun i => if i = 0 then .int v else .int 0 }
def mXA (xb : Block) : Mem :=
  { blocks := fun b => if b = 0 then some xb else if b = 2 then some addFn else none, next := 5, clock := 1,
    vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

theorem mXA_small {xb : Block} (h : xb.size ≤ 16 ∧ xb.align ∣ 16 ∧ xb.addr = none) : Small (mXA xb) := by
  refine ⟨fun b blk hb => ?_, rfl⟩
  simp only [mXA] at hb
  split at hb
  · cases hb; subst_vars; exact ⟨by decide, h⟩
  · split at hb
    · cases hb; subst_vars; exact ⟨by decide, by decide, by decide, rfl⟩
    · cases hb

theorem mXA_update (xb xb' : Block) : (mXA xb).update 0 xb' = mXA xb' := by
  unfold Mem.update mXA; congr 1; funext b; by_cases h : b = 0 <;> simp [h]

/-- After allocating and assigning `add`'s parameters. -/
def m1X (xb : Block) : Mem :=
  ((mXA xb).alloc 4 4).1.update 5 (Mem.setBytes (parBlk 1) 0 ((bytesOfInt 4 (convInt T .int 40)).map .int))
def m2X (xb : Block) : Mem :=
  ((m1X xb).alloc 4 4).1.update 6 (Mem.setBytes (parBlk 2) 0 ((bytesOfInt 4 (convInt T .int 2)).map .int))

/-- `add(40, 2)` with its operands evaluated. -/
def callE : RExpr := .op callNodeI intTy [.val (.ptr (.blk 2 0)) [], .val (.int 40) [], .val (.int 2) []]

/-- A store of 1 to `x`, pending: `x++`'s (`rmw`) or `x = 1`'s. -/
def stB (rmw : Bool) : PendStore := ⟨0, 0, [.int 1, .int 0, .int 0, .int 0], rmw⟩
def stX : PendStore := stB true
def stXa : PendStore := stB false

/-- `x = 1`'s write. -/
def wX : Footprint := [⟨true, 0, 0, 4, false, false, false⟩]

/-- No operands conflict while only the left one has touched anything. -/
theorem plus_call_no_conflict (k₀ : RExpr) (hk₀ : ∀ n ty kids r' e', ¬ Plug k₀ (.op n ty kids) r' e') :
    ¬ ExprConflict (.op plusNode intTy [k₀, callE]) := by
  rintro ⟨n', ty', kids', r', e', hp, i, j, ki, kj, hij, hi, hj, hc⟩
  cases hp with
  | here =>
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at hi hj <;> subst hi hj <;>
      first | exact hij rfl | (obtain ⟨x, hx, y, hy, -⟩ := hc; simp [RExpr.touched, touchedList, callE] at hx hy)
  | @kid _ _ _ i' _ _ _ _ hk hp' =>
    rcases i' with _ | _ | i' <;> simp at hk <;> subst hk
    · exact hk₀ _ _ _ _ _ hp'
    · cases hp' with
      | here =>
        rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;> simp at hi hj <;> subst hi hj <;>
          first | exact hij rfl | (obtain ⟨x, hx, y, hy, -⟩ := hc; simp [RExpr.touched] at hx hy)
      | @kid _ _ _ i'' _ _ _ _ hk' hp'' =>
        rcases i'' with _ | _ | _ | i'' <;> simp at hk' <;> subst hk' <;> cases hp''

/-- `add` is entered from `k₀ + add(40, 2)`, the caller suspended with
`k₀` as it is; the callee's memory has `x`'s block as it was. -/
theorem enter_add (E : EnvSpec) (c : ExprCont) (k : Cont) (stk : List Frame) (xb : Block)
    (hx : xb.size ≤ 16 ∧ xb.align ∣ 16 ∧ xb.addr = none) (k₀ : RExpr)
    (hk₀ : ∀ n ty kids r' e', ¬ Plug k₀ (.op n ty kids) r' e') (hr : k₀.rmwOpen = false) :
    ∃ a' m' bs, Step L2 E log (.expr (.op plusNode intTy [k₀, callE]) c k actA stk (mXA xb)) none
      (.stmt addBody.body (.endBlock bs .stop) a'
        (.internal (.op plusNode intTy [k₀, .hole []]) c k actA :: stk) m') ∧ m'.blocks 0 = some xb := by
  have h₁ := small_alloc (mXA xb) 4 4 (mXA_small hx) (by show 5 < 8; decide) (by decide) (by decide)
  have hs₁ : Mem.Initialise ((mXA xb).alloc 4 4).1 (.int 4 true) 4 (.blk 5 0) (.int (convInt T .int 40)) 5 0
      (m1X xb) :=
    .mk (.blk rfl rfl rfl (by show 0 + 4 ≤ 4; decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl rfl
  have h₂ := small_alloc (m1X xb) 4 4 (small_store _ _ _ _ _ _ _ _ h₁ hs₁) (by show 6 < 8; decide) (by decide)
    (by decide)
  have hs₂ : Mem.Initialise ((m1X xb).alloc 4 4).1 (.int 4 true) 4 (.blk 6 0) (.int (convInt T .int 2)) 6 0
      (m2X xb) :=
    .mk (.blk rfl rfl rfl (by show 0 + 4 ≤ 4; decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl rfl
  refine ⟨_, m2X xb, _, .call (plus_call_no_conflict k₀ hk₀) (.internal (p := .blk 2 0) (b := 2) (u := 1) (sym := "add")
    (fty := addTyI) (ty := intTy)
    (fn := SemTests.ex (.var (.global "add"))) (args := #[SemTests.ex (.intConst 40), SemTests.ex (.intConst 2)])
    (kids := [.val (.ptr (.blk 2 0)) [], .val (.int 40) [], .val (.int 2) []])
    (fps := [[], [], []])
    (.kid (i := 1) (k := callE) rfl .here) rfl ?_ rfl rfl rfl rfl rfl rfl
    (Linked.compatTy_none (by decide))
    (.cons (.inl (Linked.compatTy_none rfl)) (.cons (.inl (Linked.compatTy_none rfl)) .nil)) (by simp [Passable, Val.Indet]) rfl
    (.cons (v := .int 40) rfl rfl ⟨_, small_consistent _ h₁⟩ hs₁
      (.cons (v := .int 2) rfl rfl ⟨_, small_consistent _ h₂⟩ hs₂ .nil)))
    (by simp [RExpr.rmwOpen, rmwOpenList, heldRead, hr, callE]), rfl⟩
  rintro (_ | _ | _ | i) (_ | _ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all

/-- `enter_add` under a pending store (`Plug.pend`): `add` is entered
from `.pend st (k₀ + add(40, 2))` when `st` is an assignment's, the
caller suspended with the store still pending around the hole. -/
theorem enter_add_pend (E : EnvSpec) (c : ExprCont) (k : Cont) (stk : List Frame) (xb : Block)
    (hx : xb.size ≤ 16 ∧ xb.align ∣ 16 ∧ xb.addr = none) (k₀ : RExpr)
    (hk₀ : ∀ n ty kids r' e', ¬ Plug k₀ (.op n ty kids) r' e') (hr : k₀.rmwOpen = false) (st : PendStore)
    (hst : st.rmw = false) :
    ∃ a' m' bs, Step L2 E log (.expr (.pend st (.op plusNode intTy [k₀, callE])) c k actA stk (mXA xb)) none
      (.stmt addBody.body (.endBlock bs .stop) a'
        (.internal (.pend st (.op plusNode intTy [k₀, .hole []])) c k actA :: stk) m') ∧ m'.blocks 0 = some xb := by
  have h₁ := small_alloc (mXA xb) 4 4 (mXA_small hx) (by show 5 < 8; decide) (by decide) (by decide)
  have hs₁ : Mem.Initialise ((mXA xb).alloc 4 4).1 (.int 4 true) 4 (.blk 5 0) (.int (convInt T .int 40)) 5 0
      (m1X xb) :=
    .mk (.blk rfl rfl rfl (by show 0 + 4 ≤ 4; decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl rfl
  have h₂ := small_alloc (m1X xb) 4 4 (small_store _ _ _ _ _ _ _ _ h₁ hs₁) (by show 6 < 8; decide) (by decide)
    (by decide)
  have hs₂ : Mem.Initialise ((m1X xb).alloc 4 4).1 (.int 4 true) 4 (.blk 6 0) (.int (convInt T .int 2)) 6 0
      (m2X xb) :=
    .mk (.blk rfl rfl rfl (by show 0 + 4 ≤ 4; decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl rfl
  refine ⟨_, m2X xb, _, .call (fun ⟨_, _, _, _, _, hp, hc⟩ => by
      cases hp with | pend hp => exact plus_call_no_conflict k₀ hk₀ ⟨_, _, _, _, _, hp, hc⟩) (.internal (p := .blk 2 0) (b := 2) (u := 1) (sym := "add")
    (fty := addTyI) (ty := intTy)
    (fn := SemTests.ex (.var (.global "add"))) (args := #[SemTests.ex (.intConst 40), SemTests.ex (.intConst 2)])
    (kids := [.val (.ptr (.blk 2 0)) [], .val (.int 40) [], .val (.int 2) []])
    (fps := [[], [], []])
    (.pend (.kid (i := 1) (k := callE) rfl .here)) rfl ?_ rfl rfl rfl rfl rfl rfl
    (Linked.compatTy_none (by decide))
    (.cons (.inl (Linked.compatTy_none rfl)) (.cons (.inl (Linked.compatTy_none rfl)) .nil)) (by simp [Passable, Val.Indet]) rfl
    (.cons (v := .int 40) rfl rfl ⟨_, small_consistent _ h₁⟩ hs₁
      (.cons (v := .int 2) rfl rfl ⟨_, small_consistent _ h₂⟩ hs₂ .nil)))
    (by simp [RExpr.rmwOpen, rmwOpenList, heldRead, hr, hst, callE]), rfl⟩
  rintro (_ | _ | _ | i) (_ | _ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all

theorem xB_ok (v : BitVec 8) : (xB v).size ≤ 16 ∧ (xB v).align ∣ 16 ∧ (xB v).addr = none :=
  ⟨by show 8 ≤ 16; decide, by show 4 ∣ 16; decide, rfl⟩

theorem pend_no_op (st : PendStore) (v : Val) (fp : Footprint) :
    ∀ n ty kids r' e', ¬ Plug (.pend st (.val v fp)) (.op n ty kids) r' e' := by
  intro _ _ _ _ _ h; cases h with | pend h => cases h

/-- **`add` entered with `x = 1`'s store pending** (C17 6.5.2.2p10: the
store is indeterminately sequenced with the call): the caller's
suspended expression holds the pending store, and `add` runs with `x`
still 0. The store cannot be made while `add` runs: `Red.pendFire` is a
step of the caller's expression, which waits on the hole. Not undefined:
the step is a call. -/
theorem order_call_reads_old (E : EnvSpec) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ a' m' bs, Step L2 E log
      (.expr (.op plusNode intTy [.pend stXa (.val (.int 1) wX), callE]) c k actA stk (mXA (xB 0))) none
      (.stmt addBody.body (.endBlock bs .stop) a'
        (.internal (.op plusNode intTy [.pend stXa (.val (.int 1) wX), .hole []]) c k actA :: stk) m') ∧
      m'.blocks 0 = some (xB 0) :=
  enter_add log E c k stk _ (xB_ok 0) _ (pend_no_op _ _ _) rfl

/-- **...and the store is made after the return**: `add`'s value `v`
fills the hole with the pending store kept (`Step.retInternal`: the
pending store is in the suspended expression, which the callee cannot
touch), and `Red.pendFire` then makes `x` 1, here after the call left
it 7. -/
theorem order_call_resume (E : EnvSpec) (c : ExprCont) (k : Cont) (stk : List Frame) (a' : Act) (v : Val)
    (m : Mem) (hv : Passable m v) :
    Step L2 E log (.ret v .stop a' (.internal (.op plusNode intTy [.pend stXa (.val (.int 1) wX), .hole []]) c k actA ::
        stk) m) none
      (.expr (.op plusNode intTy [.pend stXa (.val (.int 1) wX), .val v (Footprint.settleCall [])]) c k actA stk
        (m.freeAll Cont.stop.scopes)) ∧
    Red X (.pend stXa (.op plusNode intTy [.val (.int 1) wX, .val v (Footprint.settleCall [])])) (mXA (xB 7))
      (.op plusNode intTy [.val (.int 1) wX, .val v (Footprint.settleCall [])])
      (mXA (Mem.setBytes (xB 7) 0 stXa.bytes)) :=
  ⟨.retInternal hv (.kid (i := 1) rfl .here), by rw [← mXA_update (xB 7) (Mem.setBytes (xB 7) 0 stXa.bytes)]; exact .pendFire rfl rfl⟩

/-- **...also once the pending store is lifted past the `+`**
(`Red.pendLift`): the call then sits under the pending store, and
returns through it (`PlugRet.pend`), the store kept, then made by
`Red.pendFire`. A read of `x` in the callee would see the memory it was
entered with, `x` still 0 (`order_call_reads_old`). -/
theorem order_call_resume_lifted (E : EnvSpec) (c : ExprCont) (k : Cont) (stk : List Frame) (a' : Act)
    (v : Val) (m : Mem) (hv : Passable m v) :
    Red X (.op plusNode intTy [.pend stXa (.val (.int 1) wX), callE]) (mXA (xB 0))
      (.pend stXa (.op plusNode intTy [.val (.int 1) wX, callE])) (mXA (xB 0)) ∧
    Step L2 E log (.ret v .stop a'
        (.internal (.pend stXa (.op plusNode intTy [.val (.int 1) wX, .hole []])) c k actA :: stk) m) none
      (.expr (.pend stXa (.op plusNode intTy [.val (.int 1) wX, .val v (Footprint.settleCall [])])) c k actA stk
        (m.freeAll Cont.stop.scopes)) ∧
    Red X (.pend stXa (.op plusNode intTy [.val (.int 1) wX, .val v (Footprint.settleCall [])])) (mXA (xB 7))
      (.op plusNode intTy [.val (.int 1) wX, .val v (Footprint.settleCall [])])
      (mXA (Mem.setBytes (xB 7) 0 stXa.bytes)) :=
  ⟨.pendLift (i := 0) rfl rfl, .retInternal hv (.pend (.kid (i := 1) rfl .here)),
    by rw [← mXA_update (xB 7) (Mem.setBytes (xB 7) 0 stXa.bytes)]; exact .pendFire rfl rfl⟩

/-- **...and `add` is entered under the lifted store** (`Step.call`,
`Plug.pend`): from `(x = 1) + add(40, 2)` with the store pending, the
store is lifted past the `+` (`Step.exprStep` of `Red.pendLift`), and
`add` is entered with the caller suspended under the store: the frame
`order_call_resume_lifted` returns into, where the store is then made. -/
theorem order_call_enter_lifted (E : EnvSpec) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step L2 E log (.expr (.op plusNode intTy [.pend stXa (.val (.int 1) wX), callE]) c k actA stk (mXA (xB 0))) none
      (.expr (.pend stXa (.op plusNode intTy [.val (.int 1) wX, callE])) c k actA stk (mXA (xB 0))) ∧
    ∃ a' m' bs, Step L2 E log (.expr (.pend stXa (.op plusNode intTy [.val (.int 1) wX, callE])) c k actA stk
        (mXA (xB 0))) none
      (.stmt addBody.body (.endBlock bs .stop) a'
        (.internal (.pend stXa (.op plusNode intTy [.val (.int 1) wX, .hole []])) c k actA :: stk) m') := by
  refine ⟨.exprStep (plus_call_no_conflict _ (pend_no_op _ _ _)) (PlugRed.of_plug rfl .here)
    (.pendLift (i := 0) rfl rfl), ?_⟩
  obtain ⟨a', m', bs, h, -⟩ := enter_add_pend log E c k stk (xB 0) (xB_ok 0) (.val (.int 1) wX)
    (fun _ _ _ _ _ h => by cases h) rfl stXa rfl
  exact ⟨a', m', bs, h⟩

/-- **`add` is not entered with `x++`'s store pending** (C17 6.5.2.4p2:
the increment is a single evaluation with respect to the call, so the
call runs wholly before its read or wholly after its store): the
expression has a read-modify-write in progress (`RExpr.rmwOpen`), so
`Step.call` does not apply; the store is made first
(`order_call_reads_new`). -/
theorem order_call_rmw_blocked (E : EnvSpec) (c : ExprCont) (k : Cont) (stk : List Frame) (v : Val)
    (fp : Footprint) (l : Option Event) (s : State)
    (h : Step L2 E log (.expr (.op plusNode intTy [.pend stX (.val v fp), callE]) c k actA stk (mXA (xB 0))) l s) :
    RExpr.rmwOpen (.op plusNode intTy [.pend stX (.val v fp), callE]) = true ∧
      ∀ a' m' bs e', s ≠ .stmt addBody.body (.endBlock bs .stop) a' (.internal e' c k actA :: stk) m' := by
  refine ⟨rfl, fun a' m' bs e' he => ?_⟩
  subst he
  cases h with
  | call _ _ hr =>
    have h1 : RExpr.rmwOpen (.op plusNode intTy [.pend stX (.val v fp), callE]) = true := rfl
    rw [h1] at hr; cases hr

/-- **`add` entered after the store**, of `x++` or of `x = 1`:
`Red.pendFire` first, then the call, with `x` 1. Not undefined
either. -/
theorem order_call_reads_new (E : EnvSpec) (c : ExprCont) (k : Cont) (stk : List Frame) (rmw : Bool) (v : Val)
    (fp : Footprint) :
    Step L2 E log
      (.expr (.op plusNode intTy [.pend (stB rmw) (.val v fp), callE]) c k actA stk (mXA (xB 0))) none
      (.expr (.op plusNode intTy [.val v fp, callE]) c k actA stk (mXA (Mem.setBytes (xB 0) 0 stX.bytes))) ∧
    ∃ a' m' bs, Step L2 E log
      (.expr (.op plusNode intTy [.val v fp, callE]) c k actA stk
        (mXA (Mem.setBytes (xB 0) 0 stX.bytes))) none
      (.stmt addBody.body (.endBlock bs .stop) a'
        (.internal (.op plusNode intTy [.val v fp, .hole []]) c k actA :: stk) m') ∧
      m'.blocks 0 = some (Mem.setBytes (xB 0) 0 stX.bytes) := by
  refine ⟨?_, enter_add log E c k stk _ ⟨by decide, by decide, rfl⟩ _ (fun _ _ _ _ _ h => by cases h) rfl⟩
  rw [← mXA_update (xB 0) (Mem.setBytes (xB 0) 0 stX.bytes)]
  exact .exprStep (plus_call_no_conflict _ (pend_no_op _ _ _)) (PlugRed.of_plug rfl (.kid (i := 0) rfl .here))
    (.pendFire rfl rfl)

/-- The bytes `add` would read from `x` in each order: 0, then 1. -/
theorem order_call_values : Mem.getBytes (xB 0) 0 4 = [.int 0, .int 0, .int 0, .int 0] ∧
    Mem.getBytes (Mem.setBytes (xB 0) 0 stX.bytes) 0 4 = [.int 1, .int 0, .int 0, .int 0] := by decide

end Call

/-! ### An early read whose compound may be undefined (`RedUB.held`) -/

/-- `SemTestsR3`'s `x`, whose low byte is a fragment of a pointer to
block 1, with its first four bytes zeroed: what `x += 4` finds once
another operand has written `x` after the early read. -/
def xb0 : Block :=
  { SemTestsR3.fragBlk with contents := fun i => if i < 4 then .int 0 else SemTestsR3.fragBlk.contents i }
def heldMem : Mem := SemTestsR3.fragMem.update 0 xb0

/-- Putting back the bytes read gives `SemTestsR3.fragMem`. -/
theorem held_restore : heldMem.update 0 (Mem.setBytes xb0 0 (Mem.getBytes SemTestsR3.fragBlk 0 4)) =
    SemTestsR3.fragMem := by
  have hb : Mem.setBytes xb0 0 (Mem.getBytes SemTestsR3.fragBlk 0 4) = SemTestsR3.fragBlk := by
    show _ = { SemTestsR3.fragBlk with contents := SemTestsR3.fragBlk.contents }
    unfold Mem.setBytes xb0; congr 1; funext j
    by_cases h : j < 4
    · rcases j with _ | _ | _ | _ | j
      all_goals first | rfl | omega
    · simp [h, SemTestsR3.frag_bytes]
  rw [hb]; unfold heldMem Mem.update SemTestsR3.fragMem; congr 1; funext b; by_cases h : b = 0 <;> simp [h]

/-- Reading `SemTestsR3.fragMem`'s `x` as an integer exposes block 1,
whose pointer's low byte `x` holds: the memory read from is changed. -/
theorem frag_expose_changes (m₁ : Mem)
    (h : Mem.ExposeFrags SemTestsR3.fragMem (Mem.getBytes SemTestsR3.fragBlk 0 4) m₁) :
    m₁ ≠ SemTestsR3.fragMem := by
  rw [SemTestsR3.frag_bytes] at h
  cases h with
  | fragDead hd _ => exact absurd ⟨_, rfl, rfl⟩ hd
  | other hne _ => exact absurd rfl (hne _ _)
  | fragLive _ hp hr =>
    cases hp with
    | blk hb _ he =>
      cases he with
      | mk hrev hb' =>
        cases hr with
        | other _ hr => cases hr with
          | other _ hr => cases hr with
            | other _ hr =>
              cases hr
              intro heq
              have h1 := congrArg (fun m : Mem => (m.blocks 1).map Block.exposed) heq
              cases hrev with
              | fresh hb₁ _ _ =>
                simp [SemTestsR3.fragMem, SemTestsR3.tgtBlk, Mem.update, SemTests.blk0] at h1
              | known hb₁ _ _ =>
                simp [SemTestsR3.fragMem, SemTestsR3.tgtBlk, Mem.update, SemTests.blk0] at h1

/-- **An early read that would expose an object is not made**
(`Red.compoundRead`, `m₁ = m`): `x += _` on `SemTestsR3.fragMem`, whose
`x` holds a fragment of a pointer to block 1, reads `x` when the compound
steps, exposing block 1 then. An early read with the exposure left to
the compound would join the early value to a late exposure, an order C17
does not have. -/
theorem compound_read_expose_refused (r : RExpr) (bs : List AByte) (fh : Footprint) (m' : Mem) :
    ¬ Red SemTests.ctxA (.op SemTestsR2.compNode intTy [.loc (.blk 0 0) [], r]) SemTestsR3.fragMem
      (.op SemTestsR2.compNode intTy [.loc (.blk 0 0) [], r, .val (.agg bs) fh]) m' := by
  intro h
  cases h with
  | compoundRead hl _ ha _ _ _ hld he _ _ =>
    subst he
    simp only [compoundLhs, SemTestsR2.compNode, Option.some.injEq] at hl; subst hl
    cases ha
    cases hld with
    | mk hres hb hd =>
      cases hres
      simp only [SemTestsR3.fragMem, ite_true, Option.some.injEq] at hb; subst hb
      cases hd with
      | int hx _ => exact frag_expose_changes _ hx rfl
      | indet _ _ hx _ => exact frag_expose_changes _ hx rfl

/-- **`x += 4` with `x` read early is undefined when it would be with the
bytes read** (`RedUB.held`): the bytes held are `SemTestsR3.fragBlk`'s,
in whose placements at `0x7ffffffc` the sum is out of `int`'s range
(`SemTestsR3.compound_placement_ub`), whatever `x` holds now, and
whatever the held read's footprint (`heldFoot`). -/
theorem held_placement_ub (fh : Footprint) :
    RedUB SemTests.ctxA (.op SemTestsR2.compNode intTy
      [.loc (.blk 0 0) [], .val (.int 4) [], .val (.agg (Mem.getBytes SemTestsR3.fragBlk 0 4)) fh]) heldMem :=
  .held rfl rfl (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl
    (held_restore ▸ SemTestsR3.compound_placement_ub)

/-! ### A held read's conflicts, found at the read (`heldFoot`)

`(g.i += v) + (g.i = 1)`, with `v` a `volatile int`: in the order that
reads `g.i` early and then stores 1 to it, the read and the store are
unsequenced (C17 6.5p2), and the execution is undefined as soon as both
are made, before `v` is read. -/

/-- `g.i += _`. -/
def cIN : ExprNode := .compoundAssign .add kInt gI (rv (.intConst 1) intTy) intTy .intPromotion .assign false

/-- `v`, a `volatile int`, read: an event (`VolStep.load`). -/
def vRead : Ast.Expr :=
  rv (.conv .lvalue (ex (.var (.global "v")) (.mk (.int .int) { volatile := true } none)) false false) intTy

/-- `g.i`'s bytes, zero. -/
def heldI : List AByte := Mem.getBytes (uBlk 0) 0 4

/-- `g.i += v` with `g.i` read early, its read in the held operand's
footprint (no call is left in `v`). -/
def heldIR : RExpr := .op cIN intTy [.loc (.blk 0 0) [], .src vRead, .val (.agg heldI) [rI]]

/-- **The held operand has the read's access** (`Red.compoundRead`,
`heldFoot`): no call or builtin is left in `v`, and the read meets no
access made so far. The read is a read-modify-write in progress
(`RExpr.rmwOpen`): no call starts while it is held. -/
theorem held_read_touch :
    Red X (.op cIN intTy [.loc (.blk 0 0) [], .src vRead]) (uMem 0) heldIR (uMem 0) ∧ heldIR.rmwOpen = true := by
  refine ⟨?_, rfl⟩
  rw [heldIR, show [rI] = heldFoot ⟨false, 0, 0, 4, false, false, lvRepr gI⟩ [] (.src vRead) by decide]
  exact .compoundRead (c := .int 4 true) (al := 4) rfl rfl rfl rfl rfl
    (fun ⟨_, _, _, _, _, _, _, hp, _⟩ => by cases hp)
    (.mk (blk := uBlk 0) (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4)))
      rfl (decode_ints [0, 0, 0, 0] (by decide))) rfl rfl rfl

/-! With `x` an `int` at offset 0 and `volatile int v`, holding 7, at
offset 4 of block 0 (`SemTestsVolatile.mem`, revealed at 16): `(x += v)
+ (x = 1)`, with the designators evaluated. -/

/-- `x`, an `int`. -/
def xLv : Ast.Expr := .mk (.var (.global "x")) intTy .lvalue default

/-- `x += _`, and `x = 1` with its operands evaluated. -/
def cXN : ExprNode := .compoundAssign .add kInt xLv (rv (.intConst 1) intTy) intTy .intPromotion .assign false
def asgX : RExpr := .op (.assign xLv (rv (.intConst 1) intTy)) intTy [.loc (.blk 0 0) [], .val (.int 1) []]

/-- The memory: `x` zero, `v` seven. -/
def mXV : Mem := SemTestsVolatile.mem 8 SemTestsVolatile.seven

/-- `x`'s bytes, read early. -/
def heldX : List AByte := Mem.getBytes (SemTestsVolatile.blk 8 SemTestsVolatile.seven) 0 4

/-- `x += v` with `x` read early (its access held: no call is left in
`v`'s read and nothing has touched `x`), `v` not read yet. -/
def heldXR : RExpr := .op cXN intTy [.loc (.blk 0 0) [], SemTestsVolatile.vload, .val (.agg heldX) [rI]]

/-- `x += v` with `x` read early, `v` read. -/
def heldXV : RExpr :=
  .op cXN intTy [.loc (.blk 0 0) [], .val (.int 7) [⟨false, 0, 4, 4, false, false, false⟩], .val (.agg heldX) [rI]]

/-- `(x += v) + k`. -/
def plusX (h k : RExpr) : RExpr := .op SemTests.plusNode intTy [h, k]

/-- The read of `x`: the compound's early read, with its access. -/
theorem held_x_read (a : Act) :
    Red ⟨SemTestsVolatile.L, a⟩ (.op cXN intTy [.loc (.blk 0 0) [], SemTestsVolatile.vload]) mXV heldXR mXV := by
  rw [heldXR, show [rI] = heldFoot ⟨false, 0, 0, 4, false, false, lvRepr xLv⟩ [] SemTestsVolatile.vload by decide]
  exact .compoundRead (c := .int 4 true) (al := 4) rfl rfl rfl rfl rfl
    (fun ⟨_, _, _, _, _, _, _, hp, _⟩ => by
      cases hp with
      | @kid _ _ _ i _ _ _ _ hk hp => rcases i with _ | i <;> simp [SemTestsVolatile.vload] at hk; subst hk; cases hp)
    (.mk (.blk rfl rfl rfl (by decide) (SemTestsVolatile.aligned0 rfl rfl (by decide))) rfl
      (decode_ints [0, 0, 0, 0] (by decide))) rfl rfl rfl

/-- `x = 1`'s step, its store made. -/
theorem asg_x_step (a : Act) : ∃ m', Red ⟨SemTestsVolatile.L, a⟩ asgX mXV (.val (.int 1) [wI]) m' :=
  ⟨_, .assign (c := .int 4 true) (al := 4) rfl rfl (noConflict_nil_left _)
    (.mk (.blk rfl rfl rfl (by decide) (SemTestsVolatile.aligned0 rfl rfl (by decide))) rfl rfl rfl)
    (by simp [WriteClash])⟩

/-- **`(x += v) + (x = 1)` is undefined before `v` is read**
(`Step.exprConflictUB`): the compound reads `x` early (no conflict
yet), and in that state `v`'s read may be made, with its event
(`Step.vol`: the control); or `x = 1` makes its store, and the `+` then
has two operands whose accesses conflict, with `v` still unread. -/
theorem held_conflict_at_read (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (a : Act)
    (stk : List Frame) :
    Step SemTestsVolatile.L E log (.expr (plusX (.op cXN intTy [.loc (.blk 0 0) [], SemTestsVolatile.vload]) asgX)
        c k a stk mXV) none (.expr (plusX heldXR asgX) c k a stk mXV) ∧
      Step SemTestsVolatile.L E log (.expr (plusX heldXR asgX) c k a stk mXV)
        (some (.vol false 20 (.mk 32 7))) (.expr (plusX heldXV asgX) c k a (recordEv stk (.vol false 20 (.mk 32 7))) mXV) ∧
      ∃ m', Step SemTestsVolatile.L E log (.expr (plusX heldXR asgX) c k a stk mXV) none
          (.expr (plusX heldXR (.val (.int 1) [wI])) c k a stk m') ∧
        Step SemTestsVolatile.L E log (.expr (plusX heldXR (.val (.int 1) [wI])) c k a stk m') none .wrong := by
  obtain ⟨m', hs⟩ := asg_x_step a
  refine ⟨.exprStep (noConflict_le1 _ (by decide)) (PlugRed.of_plug rfl (.kid (i := 0) rfl .here)) (held_x_read a),
    .vol (noConflict_le1 _ (by decide)) (.kid (i := 0) rfl (.kid (i := 1) rfl .here))
      SemTestsVolatile.vol_read_stored_value,
    m', .exprStep (noConflict_le1 _ (by decide)) (PlugRed.of_plug rfl (.kid (i := 1) rfl .here)) hs,
    .exprConflictUB (r' := .hole []) .here ⟨0, 1, _, _, by decide, rfl, rfl, by
      simp only [heldXR, RExpr.touched, touchedList]; unfold Conflict Touch.Same rI wI; decide⟩⟩

/-- **After the store, every step is silent and to undefined behaviour**:
the `+` has a conflict (`ExprConflict`), so no redex steps
(`Step.exprStep`) and no volatile access is made (`Step.vol`,
`Step.volRMW`): `v`'s read, and its event, cannot follow, though it
could before the store (`held_conflict_at_read`). With the held read's
access withheld there would be no conflict and `v`'s read would be
made. -/
theorem held_conflict_only_ub (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (a : Act)
    (stk : List Frame) (m : Mem) (l : Option Event) (s' : State)
    (h : Step SemTestsVolatile.L E log (.expr (plusX heldXR (.val (.int 1) [wI])) c k a stk m) l s') :
    l = none ∧ s' = .wrong := by
  have hc : ExprConflict (plusX heldXR (.val (.int 1) [wI])) :=
    ⟨_, _, _, .hole [], _, .here, ⟨0, 1, _, _, by decide, rfl, rfl, by
      simp only [heldXR, RExpr.touched, touchedList]; unfold Conflict Touch.Same rI wI; decide⟩⟩
  cases h with
  | exprStep hn => exact absurd hc hn
  | call hn => exact absurd hc hn
  | vol hn => exact absurd hc hn
  | trap hn => exact absurd hc hn
  | stmtExprS hn => exact absurd hc hn
  | asmNext hd => cases hd
  | asmEnter hd => cases hd
  | volRMW hn | volRMWUB hn | volRMWReadConflictUB hn | asmVolRMWConflictUB hn => exact absurd hc hn
  | atomic hn => exact absurd hc hn
  | atomicVol hn => exact absurd hc hn
  | _ => exact ⟨rfl, rfl⟩

/-- A call: `add(40, 2)`, unevaluated. -/
def addE : Ast.Expr := rv SemTestsR1.callNodeI intTy

/-- **With a call left, the held operand has no access** (`heldFoot`):
in `g.i += ((g.i = 2, 0) ? add(40, 2) : 1)`, a read made early is given
up if the call is made (`Red.compoundDrop`), and then comes after it, so
it is in no conflict yet. -/
theorem held_foot_call_left :
    heldFoot rI [] (.src (rv (.cond (rv (.comma (rv (.assign gI (rv (.intConst 2) intTy)) intTy)
      (rv (.intConst 0) intTy)) intTy) addE (rv (.intConst 1) intTy)) intTy)) = [] := by decide

/-- A settled write of `g.i`: the comma's, or one settled by a call. -/
def wIc : Touch := ⟨true, 0, 0, 4, true, true, false⟩

/-- **A held read that meets an access already made has no access**
(`heldFoot`), as the compound's own check would not count every such
meeting (`CompoundNoConflict`): in `*(g.i = 5, &g.i) += v` the settled
write is in the left operand, which the read comes after; in
`g.i += add(g.i = 4, 0) + v`, after `add` returns, the write is settled
by the call, which the compound's operation comes after (C17 6.5.16.2p3,
6.5.2.2p10). Both are defined, and an access in the held operand would
make `KidsConflict` find them undefined. -/
theorem held_foot_met :
    heldFoot rI [wIs] (.src vRead) = [] ∧ CompoundNoConflict [wIs] rI [] ∧ Conflict [rI] [wIs] ∧
      heldFoot rI [] (.op SemTests.plusNode intTy [.val (.int 4) [wIc], .src vRead]) = [] ∧
      CompoundNoConflict [] rI [wIc] ∧ Conflict [rI] [wIc] := by
  refine ⟨by decide, ⟨?_, by decide⟩, by decide, by decide, ⟨?_, by decide⟩, by decide⟩
  · exact fun i j f g hij hi hj => by
      rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at hi hj <;> subst hi hj <;> first
        | exact absurd rfl hij | decide
  · exact noConflict_nil_left _

/-- **A held read that meets any access already made has no access**
(`heldFoot`), whether or not the compound's check exempts that access:
an unsettled write in the left operand, with which the compound's store
is undefined (`WriteClash`), and a write in the right operand not
settled by a call, as in `g.i += (g.i = 1, v)` read after the comma,
which the compound's check rejects (`CompoundNoConflict`). Both are
undefined, found when the compound steps, as without an early read: a
call completed since the access may have ordered it before the read,
which the footprints do not record (*Known imprecisions*). -/
theorem held_foot_late :
    heldFoot rI [wI] (.src vRead) = [] ∧
      heldFoot rI [] (.seqd (.comma (rv (.assign gI (rv (.intConst 1) intTy)) intTy) vRead) intTy [wIs]
        (.src vRead)) = [] ∧
      ¬ CompoundNoConflict [] rI [wIs] := by
  refine ⟨by decide, by decide, fun ⟨_, h⟩ => h ?_⟩
  unfold Conflict Touch.Same rI wIs; decide

/-- The read of `*q` (`q` a `char *` to `g`): a byte that may be another
object's representation (`lvRepr`, `Touch.repr`). -/
def rBr : Touch := ⟨false, 0, 0, 1, false, false, true⟩

/-- **The held access has the lvalue's representation flag** (PR #192,
`Touch.Same`): `(g.c += v) + (g.i = 1)` reads `g.c`, a member, another
object than `g.i` that overlaps it (C17 6.2.5p20), so the held read does
not conflict with the store; `(*q += v) + (g.i = 1)` reads a byte of
`g.i`'s representation through `q`, which does (6.5p2). -/
theorem held_foot_repr :
    Red X (.op cN charTy [.loc (.blk 0 0) [], .src vRead]) (uMem 0)
        (.op cN charTy [.loc (.blk 0 0) [], .src vRead, .val (.agg heldB) [rB]]) (uMem 0) ∧
      Red X (.op dN charTy [.loc (.blk 0 0) [], .src vRead]) (uMem 0)
        (.op dN charTy [.loc (.blk 0 0) [], .src vRead, .val (.agg heldB) [rBr]]) (uMem 0) ∧
      ¬ KidsConflict [.op cN charTy [.loc (.blk 0 0) [], .src vRead, .val (.agg heldB) [rB]], .val (.int 1) [wI]] ∧
      KidsConflict [.op dN charTy [.loc (.blk 0 0) [], .src vRead, .val (.agg heldB) [rBr]], .val (.int 1) [wI]] := by
  refine ⟨?_, ?_, ?_, ⟨0, 1, _, _, by decide, rfl, rfl, by
    simp only [RExpr.touched, touchedList]; unfold Conflict Touch.Same rBr wI; decide⟩⟩
  · rw [show [rB] = heldFoot ⟨false, 0, 0, 1, false, false, lvRepr gMemberC⟩ [] (.src vRead) by decide]
    exact .compoundRead (c := .int 1 true) (al := 1) rfl rfl rfl rfl rfl
      (fun ⟨_, _, _, _, _, _, _, hp, _⟩ => by cases hp) (uMem_low_byte 0 0 (by decide) (by decide)) rfl rfl rfl
  · rw [show [rBr] = heldFoot ⟨false, 0, 0, 1, false, false, lvRepr SemTestsCharMember.derefQ⟩ [] (.src vRead) by
      decide]
    exact .compoundRead (c := .int 1 true) (al := 1) rfl rfl rfl rfl rfl
      (fun ⟨_, _, _, _, _, _, _, hp, _⟩ => by cases hp) (uMem_low_byte 0 0 (by decide) (by decide)) rfl rfl rfl
  · rintro ⟨i, j, ki, kj, hij, hi, hj, hc⟩
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at hi hj <;> subst hi hj <;>
      first | exact hij rfl | (revert hc; simp only [RExpr.touched, touchedList]; unfold Conflict Touch.Same rB wI; decide)

/-! ### A builtin that acts as a callee: `i++ + __builtin_add_overflow(5, 0, &i)` -/

/-- `i++`'s store of 1 to `SemTests.intObj`'s `int` (at 0), pending. -/
def stI : PendStore := ⟨0, 0, (bytesOfInt 4 1).map .int, true⟩

/-- The overflow builtin's step, storing 5 to `i`, from a memory whose
block 0 is `blk` (`SemTests.intObj`'s, with any contents). -/
theorem ovf5_step (blk : Block) (hs : blk.size = 8) (ha : blk.align = 4) (hl : blk.alive = true)
    (hk : blk.kind = .object true) :
    Red SemTests.ctxA (SemTestsOverflow.ovfR .add 5 0 (.blk 0 0)) (SemTests.mem1 blk) (.val (.int 0) [])
      (((SemTests.mem1 blk).commit (.blk 0 0) true).update 0 (Mem.setBytes blk 0 ((bytesOfInt 4 5).map .int))) := by
  unfold SemTestsOverflow.ovfR
  exact .overflow (k := .int) (pq := intTy) (c := .int 4 true) (al := 4) (b := 0) (off := 0) rfl rfl rfl
    (SemTestsOverflow.noConflict_first _)
    (.mk (.blk rfl (by simp [hl]) (by simp [Block.isObject, hk]) (by rw [hs]; decide)
      (aligned_of _ _ blk 0 4 rfl (by rw [ha]; exact Nat.dvd_refl 4) (Nat.dvd_zero 4)))
      rfl (by simp [Block.isWritable, hk]) rfl)

/-- **`i++ + __builtin_add_overflow(5, 0, &i)` may leave `i` 1** (docs/C-SEMANTICS.md,
Known imprecisions, *Callee-like builtins and deferred read-modify-write
stores*): the builtin acts as a callee, but its step is no call, so a
read-modify-write in progress (`RExpr.rmwOpen`) does not hold it back:
with `i++`'s store pending (from 0), the builtin stores 5 and the store
then makes `i` 1. With the store made first the builtin leaves 5; with
the builtin first, `i++` then reads 5 and leaves 6. 1 is more than the
call model intends; none is undefined in this expression, though a later
use of the extra outcome can be (docs/C-SEMANTICS.md). -/
theorem rmw_builtin_outcomes (fp : Footprint) :
    RExpr.rmwOpen (.op SemTests.plusNode intTy [.pend stI (.val (.int 0) fp), SemTestsOverflow.ovfR .add 5 0 (.blk 0 0)])
      = true ∧
    (∃ m₁ m₂ blk, Red SemTests.ctxA (SemTestsOverflow.ovfR .add 5 0 (.blk 0 0)) SemTests.intObj (.val (.int 0) []) m₁ ∧
      Red SemTests.ctxA (.pend stI (.val (.int 0) fp)) m₁ (.val (.int 0) fp) m₂ ∧ m₂.blocks 0 = some blk ∧
      Mem.getBytes blk 0 4 = (bytesOfInt 4 1).map .int) ∧
    (∃ m₁ m₂ blk, Red SemTests.ctxA (.pend stI (.val (.int 0) fp)) SemTests.intObj (.val (.int 0) fp) m₁ ∧
      Red SemTests.ctxA (SemTestsOverflow.ovfR .add 5 0 (.blk 0 0)) m₁ (.val (.int 0) []) m₂ ∧ m₂.blocks 0 = some blk ∧
      Mem.getBytes blk 0 4 = (bytesOfInt 4 5).map .int) := by
  refine ⟨rfl, ⟨_, _, _, ovf5_step _ rfl rfl rfl rfl, .pendFire rfl rfl, rfl, by decide⟩, ?_⟩
  have h₁ : (SemTests.intObj.update 0 (Mem.setBytes (SemTests.blk0 8 4 (.object true) .unit none false) 0 stI.bytes)) =
      SemTests.mem1 (Mem.setBytes (SemTests.blk0 8 4 (.object true) .unit none false) 0 stI.bytes) := by
    unfold SemTests.intObj SemTests.mem1 Mem.update; congr 1; funext b; by_cases h : b = 0 <;> simp [h]
  refine ⟨_, _, _, .pendFire rfl rfl, h₁ ▸ ovf5_step _ rfl rfl rfl rfl, rfl, by decide⟩


/-- **...as steps of the full expression** (`Step.exprStep`): in `i++ +
__builtin_add_overflow(5, 0, &i)` with `i++`'s store pending, the builtin
steps although a read-modify-write is in progress (`RExpr.rmwOpen`), and
the store, made after it, leaves `i` 1. -/
theorem rmw_builtin_steps (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ m₁ m₂ blk,
      Step SemTests.L2 E log (.expr (.op SemTests.plusNode intTy [.pend stI (.val (.int 0) []), SemTestsOverflow.ovfR .add 5 0 (.blk 0 0)])
        c k SemTests.actA stk SemTests.intObj) none
        (.expr (.op SemTests.plusNode intTy [.pend stI (.val (.int 0) []), .val (.int 0) []]) c k SemTests.actA stk m₁) ∧
      Step SemTests.L2 E log (.expr (.op SemTests.plusNode intTy [.pend stI (.val (.int 0) []), .val (.int 0) []]) c k SemTests.actA stk m₁) none
        (.expr (.op SemTests.plusNode intTy [.val (.int 0) [], .val (.int 0) []]) c k SemTests.actA stk m₂) ∧
      m₂.blocks 0 = some blk ∧ Mem.getBytes blk 0 4 = (bytesOfInt 4 1).map .int := by
  obtain ⟨-, ⟨m₁, m₂, blk, h₁, h₂, hb, hv⟩, -⟩ := rmw_builtin_outcomes []
  refine ⟨m₁, m₂, blk, .exprStep (SemTestsCompoundCall.noConflict_le1 _ (by decide)) ?_ h₁,
    .exprStep (SemTestsCompoundCall.noConflict_le1 _ (by decide)) (PlugRed.of_plug rfl (.kid (i := 0) rfl .here)) h₂, hb, hv⟩
  simp only [PlugRed, SemTestsOverflow.ovfR, RExpr.isBuiltin]
  exact .kid (i := 1) rfl .here
/-- **A full expression with a pending store does not end**: from
`.expr (.pend st e) .discard k`, no step reaches the statement after it
(`Step.discardV` and every other rule ending an expression take a `.val`
or `.loc`, `pend_not_done`); a call it makes runs on a new frame. So the
store is made before the full expression's sequence point. -/
theorem pend_no_completion (E : EnvSpec) (log : List Event) (st : PendStore) (e : RExpr) (k : Cont) (a : Act)
    (stk : List Frame) (m : Mem) (l : Option Event) (s' : State)
    (h : Step SemTests.L2 E log (.expr (.pend st e) .discard k a stk m) l s') : ∀ m', s' ≠ .stmt .null k a stk m' := by
  intro m' he
  subst he
  cases h with
  | call _ hc =>
    generalize hs : State.stmt Stmt.null k a stk m' = s at hc
    cases hc <;> first
      | cases hs
      | (simp only [State.stmt.injEq] at hs; obtain ⟨-, -, -, h, -⟩ := hs
         exact absurd (congrArg List.length h) (by simp))

end VerifiedCC.C.SemTestsEvalOrder
