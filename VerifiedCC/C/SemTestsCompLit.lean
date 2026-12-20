/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsJump
import VerifiedCC.C.SemTestsStructs
import VerifiedCC.C.SemTestsMemcpy

/-!
# Regression tests of the C semantics: compound literals and statement expressions

Definitions-only tests, like the earlier `SemTests*.lean` (whose fixtures
they reuse), of compound literals (`Red.litStart` to `Red.litDone`; C17
6.5.2.5) and GNU statement expressions (`Step.stmtExprS` to
`Step.gotoInUB`; GCC's manual, *Statement Exprs*), docs/C-SEMANTICS.md,
*Compound literals and statement expressions*. `scripts/mutation_check.py`
checks that they reject their mutations. The frontend's representation is
checked in `SemTestsCompLitFrontend.lean`, and the bit-fields of literals
(`Red.litPickBF` to `Red.litZeroBF`) in `SemTestsCompLitBF.lean`.

Compound literals:

* a run: `lit_int_runs` (`(int){7}`: the object is initialised, with the
  write, settled, in the footprint, and the literal designates it),
  `lit_incr_defined` (`++(int){1}` is defined),
  `lit_ptr_runs` (the frontend's `(T **){&*q}`, a pointer stored);
* `lit_any_order`, `lit_both_picks` (the stores' values evaluated in any
  order, 6.7.9p23; a converted value only at the head step,
  `lit_conv_waits`), `lit_write_waits`, `lit_write_first` (the writes in
  list order, 6.7.9p19, each once its value is held),
  `lit_separate_not_shared` (two `i++` written separately: each evaluated),
  `lit_hold_keeps_held` (a value held before stays),
  `lit_range_once` (a GNU range's value evaluated once and held for each
  of its elements, as GCC does);
* `lit_reeval_multi_starts`, `lit_reeval_keeps_later`,
  `lit_reeval_partial_starts` (a literal evaluated again in its object's
  lifetime starts over the earlier instance, whose bytes stay until each
  write, the determinate bytes no step writes kept),
  `lit_reeval_one_store` (6.5.2.5p15's `(struct s){ j++ }` evaluated
  again starts), `lit_reeval_zero_runs` (`(int[2]){}` evaluated again
  starts and zeroes, with its writes);
* `lit_goto_same_object` (6.5.2.5p15: a backward `goto` keeps the
  object, which is initialised again), `lit_loop_new_object`
  (6.5.2.5p16: a loop body's literal ends with each iteration, and the
  next one gets a new block), `lit_loop_next_object` (where it can be
  placed, block 2, in which the literal starts afresh);
* `lit_agg_zeroes` (a structure literal's start zeroes the bytes no
  step initialises, and only so), `lit_agg_keeps_members` (its members
  keep their old bytes until their steps), `lit_zero_step` (a zero step
  zeroes its subobject), `lit_zero_split`, `lit_zero_split_keeps` (over a
  structure: all its bytes in one step, over an earlier instance's too),
  `lit_zero_keeps_held` (a later held value kept through it);
* `lit_string_runs` (`((char[4]){"ab"})[1]`: a string step),
  `lit_wstring_member_runs` (a wide string into a member at offset 4,
  the member before it unchanged),
  `lit_reeval_string_runs` (its one covering step evaluated again),
  `lit_const_member_stuck` (a `const` member in a writable literal:
  outside the domain), `lit_p15_twice`, `lit_p15_struct` (6.5.2.5p15:
  the same object, initialised again, with an `int` literal across the
  `goto` and with the example's `struct s` literal);
* `lit_const_init` (a `const` literal is initialised, its block
  read-only, so a later store is undefined, 6.7.3p6);
* `lit_init_conflict_ub` (`(int){i++} + i`: the initialiser's write is
  unsequenced with the other operand, 6.8p4, 6.5p2),
  `lit_inits_no_conflict` (`(int[2]){i++, i++}`: the initialisers are
  indeterminately sequenced, 6.7.9p23, so defined);
* `lit_zero_conflicts_alias`, `lit_zero_array_alias` (the zeroing's
  writes, byte by byte, conflict with an unsequenced read of a member or
  an element through a pointer to the literal's earlier instance);
* `lit_volatile_member_stuck`, `lit_packed_stuck`, `lit_packed_zero_stuck`,
  `lit_packed_wstring_stuck`, `lit_packed_union_stuck` (a volatile
  member at any depth, a misaligned packed member, stored, zeroed or
  initialised from a wide string, or not initialised at all: outside the
  domain);
* `lit_flex_stuck` (a structure with a flexible array member: outside
  the domain);
* `lit_range_temp_stuck` (a GNU range designator's store assigning the
  temporary later ones read: outside the domain);
* `lit_no_access_stuck` (a store with no access: outside the domain);
* `lit_void_store_ub` (a held value that cannot be stored is undefined,
  `RedUB.litStoreUB`),
  `lit_volatile_stuck` (a volatile subobject is outside the domain:
  stuck, not undefined).

Statement expressions:

* `stmt_expr_enters` (the enclosing expression waits with a hole),
  `stmt_expr_local` (an object gets a new block, bound for the body and
  ended with the value),
  `stmt_expr_value` (the value fills it after the objects end, without
  its footprint), `stmt_expr_no_leak` (`i++ + ({ +i; })` is defined),
  `stmt_expr_lvalue`, `stmt_expr_lvalue_resolved` (the object as
  `Mem.norm` resolves it), `stmt_expr_own_lvalue_stuck` (an lvalue of its own
  object: refused), `stmt_expr_volatile_lvalue_stuck` (a volatile
  lvalue result, which GCC rejects: refused), `stmt_expr_void_comma`
  (the VLA bound shape);
* `stmt_expr_break_outer`, `stmt_expr_continue_outer` (a `break` or
  `continue` in a loop's condition is the enclosing loop's, GCC),
  `stmt_expr_return_frees` (a `return` ends the objects);
* `stmt_expr_goto_inside`, `stmt_expr_goto_inside_leave` (`Cont.seekIn`),
  `stmt_expr_goto_into_block` (entering a nested block allocates its
  object),
  `stmt_expr_goto_back_from_value` (from the value back into the
  statements, whose value is kept),
  `stmt_expr_goto_out` (a jump out ends its objects);
* `stmt_expr_alloc_ub`, `stmt_expr_goto_inside_ub` (objects that cannot
  be placed, on entry and by a `goto` inside).
-/

namespace VerifiedCC.C.SemTestsCompLit

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests (T intTy ex plusNode)
open VerifiedCC.C.SemTestsMemcpy (voidTy)
open VerifiedCC.C.SemTestsR1 (aligned_of ptrTy)
open VerifiedCC.C.SemTestsJump (actF kOuter sx cn fBody inner)

/-! ### Compound literals -/

def litName : String := "__compound_literal.0"

/-- The literal's object, of type `ty`. -/
def lvOf (ty : QualType) : LocalVar := { name := litName, type := ty, align := 8, loc := default }
def iLv : LocalVar := { name := "i", type := intTy, align := 4, loc := default }

/-- The activation: the literal's object in block 0, `i` in block 1. -/
def actOf (ty : QualType) : Act :=
  { unit := 0, fn := default, body := { params := #[], locals := #[lvOf ty, iLv], body := .null },
    locals := fun x => if x = litName then some 0 else if x = "i" then some 1 else none, va := none }

/-- The unit has the structures of `SemTestsStructs` (`struct pt` at 0). -/
def LS : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [SemTestsStructs.P] }

def XL (ty : QualType) : Ctx := { L := LS, act := actOf ty }

/-- The literal's block, holding `bytes`: of the declared type `ty` in
unit 0 of `L`, as `AllocLocals` gives it, of `ty`'s `size`, aligned to
`al` (by default 8, `lvOf`'s), read-only unless `w` (a `const` literal),
with the volatile bytes `vol`. -/
def litBlk (ty : QualType) (size : Nat) (bytes : Nat → AByte) (w : Bool := true) (L : Linked := LS)
    (al : Nat := 8) (vol : List (Nat × Nat) := []) : Block :=
  { size, align := al, contents := bytes, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object w, volatile := vol, owner := .unit, ty := L.declTy 0 ty }

/-- `i`, block 1: an `int` of unit 0 of `L`, holding 0. -/
def iBlk (L : Linked := LS) : Block :=
  { size := 4, align := 4, contents := fun _ => .int 0, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object true, volatile := [], owner := .unit, ty := L.declTy 0 intTy }

/-- Block 0, the literal's `b0`; block 1, `i`. -/
def memOf (b0 : Block) (L : Linked := LS) : Mem :=
  { blocks := fun b => if b = 0 then some b0 else if b = 1 then some (iBlk L) else none,
    next := 2, clock := 2, retMasks := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The fresh literal of type `ty` (`size` bytes, indeterminate, see
`litBlk`) in block 0, and `i` in block 1. -/
def litMem (ty : QualType) (size : Nat) (w : Bool := true) (L : Linked := LS) (al : Nat := 8)
    (vol : List (Nat × Nat) := []) : Mem :=
  memOf (litBlk ty size (fun _ => .undef) w L al vol) L

def litN (steps : Array InitStep) : ExprNode := .compoundLit litName steps
def litSrc (ty : QualType) (steps : Array InitStep) : RExpr := .src (.mk (litN steps) ty .lvalue default)

def seven : Ast.Expr := ex (.intConst 7)
def int2Ty : QualType := .mk (.array intTy (.fixed 2)) {} none
def constIntTy : QualType := .mk (.int .int) { const := true } none
def volIntTy : QualType := .mk (.int .int) { volatile := true } none
def ptrPtrTy : QualType := .mk (.pointer ptrTy) {} none

theorem al4 (ty : QualType) (n : Nat) (w : Bool) : Mem.Aligned (litMem ty n w) (.blk 0 0) 4 :=
  aligned_of _ 0 _ 0 4 rfl ⟨2, rfl⟩ (by decide)

/-- Steps that store no assignment assign no range temporary
(`RangeTemp`). -/
theorem noRange (steps : List InitStep)
    (h : ∀ st ∈ steps, ∀ p e, st = .store p e → ∀ l r ty cat loc, e ≠ .mk (.assign l r) ty cat loc) :
    ¬ RangeTemp steps := by
  rintro ⟨i, p, t, ty₁, cat₁, loc₁, rhs, ty, cat, loc, hi, -⟩
  exact h _ (List.mem_of_getElem? hi) _ _ rfl _ _ _ _ _ rfl

theorem noRange1 (st : InitStep)
    (h : ∀ p e, st = .store p e → ∀ l r ty cat loc, e ≠ .mk (.assign l r) ty cat loc) : ¬ RangeTemp [st] :=
  noRange _ fun st' hm => by simp at hm; subst hm; exact h

theorem noAssign_seven : ∀ l r ty cat loc, seven ≠ .mk (.assign l r) ty cat loc := by
  intro l r ty cat loc h; cases h

/-- The slot of a pending step of the literal of type `ty` whose value
is not held (`litOpen`). -/
abbrev op1 (ty : QualType) : RExpr := litOpen litName ty

theorem slots_nil {x : String} {ty : QualType} : LitSlots x ty [] := fun _ h => nomatch h

theorem slots_open {x : String} {ty : QualType} {hs : List RExpr} (h : LitSlots x ty hs) :
    LitSlots x ty (litOpen x ty :: hs) := by
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inl rfl
  · exact h r hr

theorem slots_val {x : String} {ty : QualType} {hs : List RExpr} {v : Val} (h : LitSlots x ty hs) :
    LitSlots x ty (.val v [] :: hs) := by
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inr ⟨v, rfl⟩
  · exact h r hr

/-- The slots of steps none of whose values is held. -/
theorem slots_lit (x : String) (ty : QualType) (steps : List InitStep) : LitSlots x ty (litSlots x ty steps) := by
  intro r hr
  simp only [litSlots, List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  exact .inl rfl

/-- The hold of a literal's one store (`Red.litHold`): its value fills
its slot. -/
theorem hold1 {X : Ctx} {x : String} {ty : QualType} {path : Array SubobjectStep} {e : Ast.Expr} {v : Val}
    {fp : Footprint} {m : Mem} :
    Red X (.op (.compoundLit x ⟨[.store path e]⟩) ty
        [.op (.compoundLit x ⟨[.store path e]⟩) ty [.val v fp], litOpen x ty]) m
      (.op (.compoundLit x ⟨[.store path e]⟩) ty [.val .void fp, .val v []]) m := by
  have h := Red.litHold (X := X) (steps := ⟨[.store path e]⟩) (path := path) (e := e) (v := v) (fp := fp) (m := m)
    (slots_open (x := x) (ty := ty) slots_nil)
  simpa [litHold] using h

/-- An `int` (or an array of them) has no volatile part. -/
theorem noVol_int (cs : Array Composite) : ¬ VolPart cs intTy := by
  intro h; cases h with | qual h => cases h

theorem noVol_int2 (cs : Array Composite) : ¬ VolPart cs int2Ty := by
  intro h; cases h with
  | qual h => cases h
  | elem h => exact noVol_int cs h

/-- The literal's `int` subobject at offset `off` of block 0 is aligned
for its access (`Red.litPick`). -/
theorem pickAligned (ty : QualType) (n off : Nat) (h : 4 ∣ off) :
    ∀ b, (XL ty).act.locals litName = some b →
      ∃ c al, accessOf (XL ty).L.target intTy = some (c, al) ∧ Mem.Aligned (litMem ty n) (.blk b off) al := by
  intro b hb
  simp [XL, actOf] at hb; subst hb
  exact ⟨_, _, rfl, aligned_of _ 0 _ off 4 rfl ⟨2, rfl⟩ h⟩

/-- The store of `(int){7}`. -/
def st7 : InitStep := .store #[] seven

/-- **A run**: `(int){7}` starts with its one step pending and its slot
open, evaluates the store's value (here already `7`), holds it, stores
it into the literal's object (an initialisation, with the write in the
footprint), and then designates the object, with that footprint
(6.5.2.5p4). -/
theorem lit_int_runs :
    Red (XL intTy) (litSrc intTy #[st7]) (litMem intTy 4) (.op (litN #[st7]) intTy [.val .void [], op1 intTy])
        (litMem intTy 4) ∧
      Red (XL intTy) (.op (litN #[st7]) intTy [.val .void [], op1 intTy]) (litMem intTy 4)
        (.op (litN #[st7]) intTy [.seqd (litN ⟨[st7]⟩) intTy [] (.src seven), op1 intTy]) (litMem intTy 4) ∧
      Red (XL intTy) (.seqd (litN ⟨[st7]⟩) intTy [] (.val (.int 7) [])) (litMem intTy 4)
        (.op (litN ⟨[st7]⟩) intTy [.val (.int 7) []]) (litMem intTy 4) ∧
      Red (XL intTy) (.op (litN #[st7]) intTy [.op (litN ⟨[st7]⟩) intTy [.val (.int 7) []], op1 intTy]) (litMem intTy 4)
        (.op (litN #[st7]) intTy [.val .void [], .val (.int 7) []]) (litMem intTy 4) ∧
      (∃ m', Red (XL intTy) (.op (litN #[st7]) intTy [.val .void [], .val (.int 7) []]) (litMem intTy 4)
        (.op (litN ⟨[]⟩) intTy [.val .void [⟨true, 0, 0, 4, true, false, false, .plain⟩]]) m') ∧
      ∀ m, Red (XL intTy) (.op (litN ⟨[]⟩) intTy [.val .void [⟨true, 0, 0, 4, true, false, false, .plain⟩]]) m
        (.loc (.blk 0 0) [⟨true, 0, 0, 4, true, false, false, .plain⟩]) m :=
  ⟨.litStart rfl rfl rfl (noVol_int _) (noRange1 _ fun _ _ h => by cases h; exact noAssign_seven),
    .litPick (i := 0) rfl rfl rfl (pickAligned _ _ 0 (Nat.dvd_zero 4)) rfl rfl (slots_open slots_nil) (fun _ => rfl),
    .litEval,
    hold1,
    ⟨_, .litStore (c := .int 4 true) (al := 4) rfl rfl rfl rfl rfl rfl
      (.mk (.blk rfl rfl rfl (by decide) (al4 _ _ true)) rfl rfl) slots_nil⟩,
    fun _ => .litDone rfl⟩

/-- The memory after `(int){1}` is initialised. -/
def init1 : Mem :=
  ((litMem intTy 4).commit (.blk 0 0) true).update 0
    (Mem.setBytes (litBlk intTy 4 (fun _ => .undef)) 0 ((bytesOfInt 4 1).map .int))

def litLv : Ast.Expr := .mk (litN #[.store #[] (ex (.intConst 1))]) intTy .lvalue default
def incLit : ExprNode := .incDec true true litLv (.signed 32) intTy false

/-- `++(int){1}` is defined (it is 2): the literal's initialisation is
sequenced before its value computation, so its write is settled in the
footprint the literal designates its object with (`Red.litStore`), and
the increment's store does not clash with it (`WriteClash`). -/
theorem lit_incr_defined :
    Red (XL intTy) (.op (litN #[.store #[] (ex (.intConst 1))]) intTy [.val .void [], .val (.int 1) []]) (litMem intTy 4)
        (.op (litN ⟨[]⟩) intTy [.val .void [⟨true, 0, 0, 4, true, false, false, .plain⟩]]) init1 ∧
    ∃ m', Red (XL intTy) (.op incLit intTy [.loc (.blk 0 0) [⟨true, 0, 0, 4, true, false, false, .plain⟩]]) init1
      (.val (.int 2) [⟨true, 0, 0, 4, true, false, false, .plain⟩, ⟨false, 0, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, false, false, false, .plain⟩]) m' := by
  refine ⟨.litStore (c := .int 4 true) (al := 4) rfl rfl rfl rfl rfl rfl
    (.mk (.blk rfl rfl rfl (by decide) (al4 _ _ true)) rfl rfl) slots_nil, ?_⟩
  have hb : init1.blocks 0 = some (Mem.setBytes (litBlk intTy 4 (fun _ => .undef)) 0 ((bytesOfInt 4 1).map .int)) := by
    simp [init1, Mem.update, Mem.commit]
  have hal : Mem.Aligned init1 (.blk 0 0) 4 := aligned_of _ 0 _ 0 4 hb (by decide) (by decide)
  refine ⟨_, .incDec (c := .int 4 true) (al := 4) (p := .blk 0 0) (b := 0) (off := 0) (m₁ := init1) (x := 1) (r := 2) (kl := .int) (kc := .int) rfl rfl rfl rfl rfl
    (.ofLoad (.mk (.blk hb rfl rfl (by decide) hal) hb ?_) (by simp)) rfl (.mk (.blk hb rfl rfl (by decide) hal) hb (by writable_bytes) rfl) ?_⟩
  · have e : Mem.getBytes (Mem.setBytes (litBlk intTy 4 (fun _ => .undef)) 0 ((bytesOfInt 4 1).map .int)) 0
        (Chunk.int 4 true).size = [.int 1, .int 0, .int 0, .int 0] := by decide
    have hv : (Val.int 1) = .int (intOfBytes true [1, 0, 0, 0]) := by decide
    rw [e, hv]
    exact .int (.other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h)
      (.other (fun _ _ h => nomatch h) .nil)))) rfl
  · unfold WriteClash; simp

/-- The frontend's compound literal `(T **){&*q}` (`++*q` with `q` a
pointer to a pointer to a VLA): the pointer value is stored, an 8-byte
write. -/
theorem lit_ptr_runs :
    ∃ m', Red (XL ptrPtrTy) (.op (litN #[st7]) ptrPtrTy [.val .void [⟨false, 1, 0, 8, false, false, false, .plain⟩],
        .val (.ptr (.blk 1 0)) []]) (litMem ptrPtrTy 8)
      (.op (litN ⟨[]⟩) ptrPtrTy [.val .void [⟨false, 1, 0, 8, false, false, false, .plain⟩, ⟨true, 0, 0, 8, true, false, false, .plain⟩]]) m' :=
  ⟨_, .litStore (c := .ptr) (al := 8) rfl rfl rfl rfl rfl rfl
    (.mk (.blk (blk := litBlk ptrPtrTy 8 (fun _ => .undef)) rfl rfl rfl (by decide)
      (aligned_of _ 0 (litBlk ptrPtrTy 8 (fun _ => .undef)) 0 8 rfl (by decide) (by decide))) rfl rfl) slots_nil⟩

/-- A path the literal's type has no bit-field at (`bfSubobject`), so
neither `Red.litPickBF` nor `Red.litZeroBF` takes its step. -/
theorem bfNone {α : Type} {o : Option α} {a : α} (h : o = some a) (hn : o = none) : False := by
  rw [hn] at h; cases h

/-- The stores of `(int[2]){a, b}`. -/
def stA (a : Ast.Expr) : InitStep := .store #[.element 0] a
def stB (b : Ast.Expr) : InitStep := .store #[.element 1] b

/-- **The stores are evaluated in any order** (6.7.9p23: the
initialisers' evaluations are indeterminately sequenced; a value with
the implicit conversion as if by assignment only first,
`lit_conv_waits`), the effects
before each settled: in `(int[2]){a, b}`, with no value held, the first
step evaluates `a` or `b`, the other store's slot still open. So `int i
= 0; ((int[2]){i++, i++})[0]` is 0 or 1. -/
theorem lit_any_order (a b : Ast.Expr) (fp : Footprint) (r' : RExpr) (m' : Mem)
    (h : Red (XL int2Ty) (.op (litN #[stA a, stB b]) int2Ty [.val .void fp, op1 int2Ty, op1 int2Ty]) (litMem int2Ty 8) r' m') :
    (r' = .op (litN #[stA a, stB b]) int2Ty
        [.seqd (litN ⟨[stA a]⟩) int2Ty fp.settle (.src a), op1 int2Ty, op1 int2Ty] ∨
      r' = .op (litN #[stA a, stB b]) int2Ty
        [.seqd (litN ⟨[stB b]⟩) int2Ty fp.settle (.src b), op1 int2Ty, op1 int2Ty]) ∧
      m' = (litMem int2Ty 8) := by
  cases h with
  | pendLift hl => simp [liftThrough, litN] at hl
  | @litPick x steps hs ty fp m lv path e off sty i _ hst =>
    rcases i with _ | _ | i <;> simp [stA, stB] at hst
    · obtain ⟨rfl, rfl⟩ := hst; exact ⟨.inl rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hst; exact ⟨.inr rfl, rfl⟩
  | litZero _ _ hs => simp [stA] at hs
  | litZeroAgg _ _ hs => simp [stA] at hs
  | litString _ _ hs => simp [stA] at hs
  | @litPickBF x steps hs ty fp m lv path e off bf i _ hst =>
    rcases i with _ | _ | i <;> simp [stA, stB] at hst
    · obtain ⟨rfl, rfl⟩ := hst; exact ⟨.inl rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hst; exact ⟨.inr rfl, rfl⟩
  | litZeroBF _ _ hs => simp [stA] at hs

/-- Both picks, for `a = 1`: the first store's value or the second's,
when `b` has no implicit conversion (`convAtWrite b = false`; else only
the first, `lit_conv_waits`). -/
theorem lit_both_picks (a b : Ast.Expr) (hb : convAtWrite b = false) :
    Red (XL int2Ty) (.op (litN #[stA a, stB b]) int2Ty [.val .void [], op1 int2Ty, op1 int2Ty]) (litMem int2Ty 8)
      (.op (litN #[stA a, stB b]) int2Ty [.seqd (litN ⟨[stA a]⟩) int2Ty [] (.src a), op1 int2Ty, op1 int2Ty]) (litMem int2Ty 8) ∧
    Red (XL int2Ty) (.op (litN #[stA a, stB b]) int2Ty [.val .void [], op1 int2Ty, op1 int2Ty]) (litMem int2Ty 8)
      (.op (litN #[stA a, stB b]) int2Ty [.seqd (litN ⟨[stB b]⟩) int2Ty [] (.src b), op1 int2Ty, op1 int2Ty]) (litMem int2Ty 8) :=
  ⟨.litPick (i := 0) rfl rfl rfl (pickAligned _ _ 0 (Nat.dvd_zero 4)) rfl rfl (slots_open (slots_open slots_nil)) (fun _ => rfl),
    .litPick (i := 1) rfl rfl rfl (pickAligned _ _ 4 (Nat.dvd_refl 4)) rfl rfl (slots_open (slots_open slots_nil))
    (fun h => absurd h (by rw [hb]; decide))⟩

/-- A value with the frontend's implicit conversion as if by assignment
to `int`, of `x`. -/
def cvI (x : Ast.Expr) : Ast.Expr := .mk (.conv .assign x false false) intTy .rvalue default

/-- **A converted value is picked only first** (`convAtWrite`): in
`(int[2]){a, x}`, with `x` a `double`, the implicit conversion of `x`
(6.7.9p11) belongs to element 1's write, after `a`'s write, so with no
value held the first step evaluates `a`, never the second value. -/
theorem lit_conv_waits (a x : Ast.Expr) (fp : Footprint) (r' : RExpr) (m' : Mem)
    (h : Red (XL int2Ty) (.op (litN #[stA a, stB (cvI x)]) int2Ty [.val .void fp, op1 int2Ty, op1 int2Ty]) (litMem int2Ty 8)
      r' m') :
    r' = .op (litN #[stA a, stB (cvI x)]) int2Ty
        [.seqd (litN ⟨[stA a]⟩) int2Ty fp.settle (.src a), op1 int2Ty, op1 int2Ty] ∧ m' = (litMem int2Ty 8) := by
  cases h with
  | pendLift hl => simp [liftThrough, litN] at hl
  | @litPick x' steps hs ty fp m lv path e off sty i _ hst =>
    rcases i with _ | _ | i <;> simp [stA, stB] at hst
    · obtain ⟨rfl, rfl⟩ := hst; exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hst
      have hc : convAtWrite (cvI x) = true → 1 = 0 := by assumption
      exact nomatch hc rfl
  | litZero _ _ hs => simp [stA] at hs
  | litZeroAgg _ _ hs => simp [stA] at hs
  | litString _ _ hs => simp [stA] at hs
  | @litPickBF x' steps hs ty fp m lv path e off bf i hlv hst =>
    rcases i with _ | _ | i <;> simp [stA, stB] at hst
    · obtain ⟨rfl, rfl⟩ := hst; exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hst
      have hbf : bfSubobject (XL int2Ty).L.target ((XL int2Ty).L.comps (XL int2Ty).act.unit) lv.type
          [.element 1] = some (off, bf) := by assumption
      cases hlv
      exact (bfNone hbf rfl).elim
  | litZeroBF _ _ hs => simp [stA] at hs

/-- **The writes are made in list order** (6.7.9p19): with the value of
`b` held and that of `a` not, nothing is written; the only step
evaluates `a`. -/
theorem lit_write_waits (a b : Ast.Expr) (v : Val) (fp : Footprint) (r' : RExpr) (m' : Mem)
    (h : Red (XL int2Ty) (.op (litN #[stA a, stB b]) int2Ty [.val .void fp, op1 int2Ty, .val v []]) (litMem int2Ty 8) r' m') :
    r' = .op (litN #[stA a, stB b]) int2Ty [.seqd (litN ⟨[stA a]⟩) int2Ty fp.settle (.src a), op1 int2Ty, .val v []] ∧
      m' = (litMem int2Ty 8) := by
  cases h with
  | pendLift hl => simp [liftThrough, litN] at hl
  | compoundDrop hl => simp [compoundLhs, litN] at hl
  | @litPick x steps hs ty fp m lv path e off sty i _ hst hsl =>
    rcases i with _ | _ | i <;> simp [stA, stB] at hst
    · obtain ⟨rfl, rfl⟩ := hst; exact ⟨rfl, rfl⟩
    · simp [litOpen] at hsl
  | litZero _ _ hs => simp [stA] at hs
  | litZeroAgg _ _ hs => simp [stA] at hs
  | litString _ _ hs => simp [stA] at hs
  | @litPickBF x steps hs ty fp m lv path e off bf i _ hst hsl =>
    rcases i with _ | _ | i <;> simp [stA, stB] at hst
    · obtain ⟨rfl, rfl⟩ := hst; exact ⟨rfl, rfl⟩
    · simp [litOpen] at hsl
  | litZeroBF _ _ hs => simp [stA] at hs

/-- And once both are held, the first write is `a`'s: element 0, the
held value of the first slot, and the second slot's value is kept for
the next write. -/
theorem lit_write_first (a b : Ast.Expr) (u v : Val) (fp : Footprint) (r' : RExpr) (m' : Mem)
    (h : Red (XL int2Ty) (.op (litN #[stA a, stB b]) int2Ty [.val .void fp, .val u [], .val v []]) (litMem int2Ty 8) r' m') :
    r' = .op (litN ⟨[stB b]⟩) int2Ty [.val .void (fp ++ [⟨true, 0, 0, 4, true, false, false, .plain⟩]), .val v []] := by
  cases h with
  | pendLift hl => simp [liftThrough, litN] at hl
  | compoundDrop hl => simp [compoundLhs, litN] at hl
  | @litPick x steps hs ty fp m lv path e off sty i _ _ hsl => rcases i with _ | _ | i <;> simp [litOpen] at hsl
  | @litPickBF x steps hs ty fp m lv path e off bf i _ _ hsl => rcases i with _ | _ | i <;> simp [litOpen] at hsl
  | litStore hb hl hs hsub hacc =>
    simp [XL, actOf] at hb; subst hb
    have e : (XL int2Ty).act.localVar litName = some (lvOf int2Ty) := rfl
    rw [e] at hl; cases hl
    simp [stA] at hs; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
    have es : subobject (XL int2Ty).L.target ((XL int2Ty).L.comps (XL int2Ty).act.unit) int2Ty [.element 0] =
      some (0, intTy) := rfl
    simp only [lvOf] at hsub; rw [es] at hsub; cases hsub
    have ea : accessOf (XL int2Ty).L.target intTy = some (.int 4 true, 4) := rfl
    rw [ea] at hacc; cases hacc; rfl
  | litZero _ _ hs => simp [stA] at hs
  | litZeroAgg _ _ hs => simp [stA] at hs
  | litString _ _ hs => simp [stA] at hs
  | litStoreBF _ hl hs hbf =>
    have e : (XL int2Ty).act.localVar litName = some (lvOf int2Ty) := rfl
    rw [e] at hl; cases hl
    simp [stA] at hs; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
    exact (bfNone hbf rfl).elim
  | litBFIndet _ hl hs hbf =>
    have e : (XL int2Ty).act.localVar litName = some (lvOf int2Ty) := rfl
    rw [e] at hl; cases hl
    simp [stA] at hs; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
    exact (bfNone hbf rfl).elim
  | litZeroBF _ _ hs => simp [stA] at hs

/-- The stores of `(int[3]){[0 ... 1] = i, [2] = ++i}` with the range's
value replicated, as a direct AST client may give them: each of the
range's two elements a store of the same expression term, at the same
source position (here both are `iR`), and `++i` its own. The pinned
frontend instead holds `i` in a `__range.N` temporary, since its
decision 56 (`frontend_lit_range_shared`). -/
def iR : Ast.Expr := ex (.conv .lvalue (.mk (.var (.local "i")) intTy .lvalue default) false false)
def incI : Ast.Expr := ex (.incDec true true (.mk (.var (.local "i")) intTy .lvalue default) (.signed 32) intTy false)
def int3Ty : QualType := .mk (.array intTy (.fixed 3)) {} none
def rngSteps : Array InitStep := #[.store #[.element 0] iR, .store #[.element 1] iR, .store #[.element 2] incI]

/-- **A range's value is evaluated once** (as GCC 11.5 at `-O0` does):
in `(int[3]){[0 ... 1] = i, [2] = ++i}`, with the range replicated
(`rngSteps`), the hold step (`Red.litHold`) holds the value of `i`
evaluated for element 0 for every pending store of the same term
(`litHold`): elements 0 and 1, not `++i`'s. Only that transition is
checked, not the later stores. -/
theorem lit_range_once (v : Val) (fp : Footprint) :
    Red (XL int3Ty) (.op (litN rngSteps) int3Ty
        [.op (litN ⟨[.store #[.element 0] iR]⟩) int3Ty [.val v fp], op1 int3Ty, op1 int3Ty, op1 int3Ty]) (litMem int3Ty 12)
      (.op (litN rngSteps) int3Ty [.val .void fp, .val v [], .val v [], op1 int3Ty]) (litMem int3Ty 12) := by
  have h := Red.litHold (X := XL int3Ty) (x := litName) (ty := int3Ty) (steps := rngSteps) (path := #[.element 0])
    (e := iR) (v := v) (fp := fp) (m := (litMem int3Ty 12)) (hs := [op1 int3Ty, op1 int3Ty, op1 int3Ty])
    (slots_open (slots_open (slots_open slots_nil)))
  have hne : incI ≠ iR := by simp [incI, iR, ex]
  have e : litHold v iR rngSteps.toList [op1 int3Ty, op1 int3Ty, op1 int3Ty] =
      [.val v [], .val v [], op1 int3Ty] := by simp [litHold, rngSteps, hne]
  rw [e] at h; exact h

/-- `i++` written at byte offset `o` of the source (as the frontend
gives each occurrence its token's offset, `SrcPos.offset`). -/
def incAt (o : Nat) : Ast.Expr :=
  .mk (.incDec false true (.mk (.var (.local "i")) intTy .lvalue default) (.signed 32) intTy false) intTy .rvalue
    { file := "t.c", line := 1, col := o, offset := o }
def sepSteps : Array InitStep := #[.store #[.element 0] (incAt 20), .store #[.element 1] (incAt 25)]

/-- **Initialisers written separately are evaluated separately**: in
`(int[2]){i++, i++}`, the two `i++` are the same expression but for
their positions, so the value of the first, held for element 0, is not
held for element 1 (`litHold` compares positions too), whose slot stays
open for its own evaluation (6.7.9p23). -/
theorem lit_separate_not_shared (v : Val) (fp : Footprint) :
    Red (XL int2Ty) (.op (litN sepSteps) int2Ty
        [.op (litN ⟨[.store #[.element 0] (incAt 20)]⟩) int2Ty [.val v fp], op1 int2Ty, op1 int2Ty]) (litMem int2Ty 8)
      (.op (litN sepSteps) int2Ty [.val .void fp, .val v [], op1 int2Ty]) (litMem int2Ty 8) := by
  have h := Red.litHold (X := XL int2Ty) (x := litName) (ty := int2Ty) (steps := sepSteps) (path := #[.element 0])
    (e := incAt 20) (v := v) (fp := fp) (m := (litMem int2Ty 8)) (hs := [op1 int2Ty, op1 int2Ty])
    (slots_open (slots_open slots_nil))
  have hne : incAt 25 ≠ incAt 20 := by simp [incAt]
  have e : litHold v (incAt 20) sepSteps.toList [op1 int2Ty, op1 int2Ty] = [.val v [], op1 int2Ty] := by
    simp [litHold, sepSteps, hne]
  rw [e] at h; exact h

/-- **Holding a value keeps a value held before**: in `(int[2]){i++,
i++}` with the second `i++`'s value `w` held first, the first's value
`v`, evaluated next, is held for element 0 and `w` stays for element 1
(`litHold`), so both are then written in list order (6.7.9p23: the
second may be evaluated first). -/
theorem lit_hold_keeps_held (v w : Val) (fp : Footprint) :
    Red (XL int2Ty) (.op (litN sepSteps) int2Ty
        [.op (litN ⟨[.store #[.element 0] (incAt 20)]⟩) int2Ty [.val v fp], op1 int2Ty, .val w []]) (litMem int2Ty 8)
      (.op (litN sepSteps) int2Ty [.val .void fp, .val v [], .val w []]) (litMem int2Ty 8) := by
  have h := Red.litHold (X := XL int2Ty) (x := litName) (ty := int2Ty) (steps := sepSteps) (path := #[.element 0])
    (e := incAt 20) (v := v) (fp := fp) (m := (litMem int2Ty 8)) (hs := [op1 int2Ty, .val w []])
    (slots_open (slots_val slots_nil))
  have hne : incAt 25 ≠ incAt 20 := by simp [incAt]
  have e : litHold v (incAt 20) sepSteps.toList [op1 int2Ty, .val w []] = [.val v [], .val w []] := by
    simp [litHold, sepSteps, hne]
  rw [e] at h; exact h

def ptTy : QualType := SemTestsStructs.ptTy

/-- The bytes of `struct pt` (`c` at 0, `x` at 4 to 7, `y` at 8 to 15)
after the start of a literal whose steps are `steps`, from contents
`old`. -/
def aggStart (steps : Array InitStep) (old : Nat → AByte) : Block :=
  Mem.setBytes (litBlk ptTy 16 old) 0 ((List.range 16).map fun j =>
    if stepsCover T SemTestsStructs.cs ptTy steps.toList j || old j != .undef then old j else .int 0)

/-- A `struct pt` literal (16 bytes) first sets the bytes no step
initialises to zero (its padding: as `Step.initAgg` for a declared
object, 6.2.6.1p6, zero is the model's choice), with no write in the
footprint: its only start. -/
theorem lit_agg_zeroes (steps : Array InitStep) (r' : RExpr) (m' : Mem)
    (h : Red (XL ptTy) (litSrc ptTy steps) (litMem ptTy 16) r' m') :
    r' = .op (litN steps) ptTy (.val .void [] :: litSlots litName ptTy steps.toList) ∧
      m' = (litMem ptTy 16).update 0 (aggStart steps (fun _ => .undef)) := by
  cases h with
  | unfold hk => cases hk
  | vmUnfold hk => cases hk
  | litStart _ hl hc =>
    have e : (XL ptTy).act.localVar litName = some (lvOf ptTy) := rfl
    rw [e] at hl; cases hl; cases hc
  | litStartAgg hb hl _ _ _ hn hblk _ _ =>
    simp only [XL, actOf, ↓reduceIte, Option.some.injEq] at hb; subst hb
    have e : (XL ptTy).act.localVar litName = some (lvOf ptTy) := rfl
    rw [e] at hl; cases hl
    have e' : objSize (XL ptTy).L.target ((XL ptTy).L.comps (XL ptTy).act.unit) (lvOf ptTy).type.ty = some 16 := rfl
    rw [e'] at hn; cases hn
    simp only [litMem, memOf, ↓reduceIte, Option.some.injEq] at hblk; subst hblk
    exact ⟨rfl, rfl⟩

/-- `(struct pt){.c = a, .x = b, .y = d}` (three stores): the bytes its
steps initialise are those of `c` (byte 0), `x` (4 to 7) and `y` (8 to
15), so its start (`lit_agg_zeroes`) zeroes only the padding, bytes 1 to
3, and keeps the members' old bytes until their own steps. -/
theorem lit_agg_keeps_members (a b d : Ast.Expr) :
    (List.range 16).map (stepsCover T SemTestsStructs.cs ptTy
        [.store #[.member 0 0] a, .store #[.member 0 1] b, .store #[.member 0 2] d]) =
      [true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true] := by
  simp [stepsCover, subobject, memberOf, SemTestsStructs.cs, SemTestsStructs.ptComp, ptTy, SemTestsStructs.ptTy,
    List.range, List.range.loop]
  decide

/-- A zero step (of an initialiser that leaves a subobject out,
6.7.9p21) zeroes that subobject, element 1 of an `int[2]` (bytes 4 to
7), with the writes in the footprint, byte by byte. -/
theorem lit_zero_step :
    Red (XL int2Ty) (.op (litN #[.zero #[.element 1]]) int2Ty [.val .void [], op1 int2Ty]) (litMem int2Ty 8)
      (.op (litN ⟨[]⟩) int2Ty [.val .void (byteWrites 0 4 4)])
      ((litMem int2Ty 8).update 0 (Mem.setBytes (litBlk int2Ty 8 (fun _ => .undef)) 4 (List.replicate 4 (.int 0)))) :=
  .litZero (n := 4) (off := 4) (sty := intTy) (fp := []) (b := 0) (blk := litBlk int2Ty 8 (fun _ => .undef))
    rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl
    ⟨4, rfl, aligned_of _ 0 _ _ _ rfl (by decide) (by decide)⟩ slots_nil

/-- A footprint test (the source shape `((struct pt){.y = 1}).y +
p->x`, with `p` pointing to the literal's earlier instance on its
second evaluation): the zero step of the literal's `x`
writes bytes 4 to 7, unsequenced with the read of `p->x` in the other
operand, so the expression is undefined (6.5p2), already while the
literal is under the member access and the lvalue conversion of `.y`.
The zero step's writes are per byte (`byteWrites`), so they meet a
scalar of any size. -/
def yOf (e : Ast.Expr) : Ast.Expr := .mk (.member e 0 2) SemTestsStructs.longTy .lvalue default

theorem lit_zero_conflicts_alias (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame)
    (m : Mem) (le : Ast.Expr) :
    Step LS E log (.expr (.op plusNode intTy
        [.op (.conv .lvalue (yOf le) false false) SemTestsStructs.longTy
          [.op (.member le 0 2) SemTestsStructs.longTy [.op (litN #[.store #[.member 0 2] seven]) ptTy
            [.val .void (byteWrites 0 4 4), op1 ptTy]]],
        .val (.int 0) [⟨false, 0, 4, 4, false, false, false, .plain⟩]]) c k (actOf ptTy) stk m) none .wrong :=
  .exprConflictUB ⟨_, _, _, .val .void [], .val .void [], .here, 0, 1, _, _, by decide, rfl, rfl,
    ⟨⟨true, 0, 4, 1, true, false, true, .plain⟩, by simp [RExpr.touched, touchedList, byteWrites, List.range, List.range.loop], _,
      List.mem_singleton_self _,
      ⟨rfl, .inr (.inl ⟨rfl, rfl, by decide, by decide⟩)⟩, .inl rfl⟩⟩

/-- A zero step over a subobject that holds a structure, here the whole
`struct pt` (`(struct pt){}`), sets its 16 bytes, padding included
(6.7.9p10), to zero in one step (`Red.litZeroAgg`), with the writes in
the footprint byte by byte, so that they meet an access to `x` (bytes 4
to 7) unsequenced with the literal (6.5p2). -/
theorem lit_zero_split :
    Red (XL ptTy) (.op (litN #[.zero #[]]) ptTy [.val .void [], op1 ptTy]) (litMem ptTy 16)
        (.op (litN ⟨[]⟩) ptTy [.val .void (byteWrites 0 0 16)])
        ((litMem ptTy 16).update 0 (Mem.setBytes (litBlk ptTy 16 (fun _ => .undef)) 0 (List.replicate 16 (.int 0)))) :=
  .litZeroAgg (n := 16) (off := 0) (sty := ptTy) (b := 0) (blk := litBlk ptTy 16 (fun _ => .undef)) (rest := [])
    rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl slots_nil

/-- **A zero step keeps a later held value**: with the value of a later
store (`x`, 7) already evaluated and held, the zero step of a structure
before it (here the slot shape only: the whole `struct pt`) takes its
own slot and leaves the held one, so the store then writes 7 without
evaluating its initialiser again (`Red.litStore` takes it next). -/
theorem lit_zero_keeps_held :
    Red (XL ptTy) (.op (litN #[.zero #[], .store #[.member 0 1] seven]) ptTy
        [.val .void [], op1 ptTy, .val (.int 7) []]) (litMem ptTy 16)
      (.op (litN ⟨[.store #[.member 0 1] seven]⟩) ptTy [.val .void (byteWrites 0 0 16), .val (.int 7) []])
      ((litMem ptTy 16).update 0 (Mem.setBytes (litBlk ptTy 16 (fun _ => .undef)) 0 (List.replicate 16 (.int 0)))) :=
  .litZeroAgg (n := 16) (off := 0) (sty := ptTy) (b := 0) (blk := litBlk ptTy 16 (fun _ => .undef))
    (rest := [.store #[.member 0 1] seven])
    rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl (slots_val slots_nil)

/-- `litMem ptTy 16` with the literal's block holding 5 in every byte: an
earlier instance's. -/
def litMem5 : Mem := memOf (litBlk ptTy 16 (fun _ => .int 5))

/-- **The zero step of a structure is one step** (on a re-evaluation of
`(struct pt){}`, over an earlier instance's bytes): its members and its
padding are zeroed together, so no initialiser sees a member zeroed and
then zeroed again after it writes it, nor a union's member zeroed in
part, and the padding is zeroed (6.7.9p10, p21). -/
theorem lit_zero_split_keeps :
    Red (XL ptTy) (.op (litN #[.zero #[]]) ptTy [.val .void [], op1 ptTy]) litMem5
        (.op (litN ⟨[]⟩) ptTy [.val .void (byteWrites 0 0 16)])
        (litMem5.update 0 (Mem.setBytes (litBlk ptTy 16 (fun _ => .int 5)) 0 (List.replicate 16 (.int 0)))) :=
  .litZeroAgg (n := 16) (off := 0) (sty := ptTy) (b := 0) (blk := litBlk ptTy 16 (fun _ => .int 5)) (rest := [])
    rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl slots_nil

/-- A structure with a flexible array member, `struct { int n; int
tail[]; }` (GNU C allows `(struct S){}` of it). -/
def famComp : Composite :=
  { tag := none, isUnion := false,
    members := #[{ name := some "n", type := intTy, offset := 0, align := 4 },
      { name := some "tail", type := .mk (.array intTy .incomplete) {} none, offset := 4, align := 4 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := true, packed := false }

/-- A footprint test, as `lit_zero_conflicts_alias`: the zero step over the whole array writes its 8 bytes
in the footprint, byte by byte, so they meet the 4-byte read of element
1 (bytes 4 to 7), unsequenced with it: undefined (6.5p2). -/
theorem lit_zero_array_alias (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame)
    (m : Mem) :
    Step LS E log (.expr (.op plusNode intTy [.op (litN ⟨[]⟩) int2Ty [.val .void (byteWrites 0 0 8)],
        .val (.int 0) [⟨false, 0, 4, 4, false, false, false, .plain⟩]]) c k (actOf int2Ty) stk m) none .wrong :=
  .exprConflictUB ⟨_, _, _, .val .void [], .val .void [], .here, 0, 1, _, _, by decide, rfl, rfl,
    ⟨⟨true, 0, 4, 1, true, false, true, .plain⟩, by simp [RExpr.touched, touchedList, byteWrites, List.range, List.range.loop], _,
      List.mem_singleton_self _,
      ⟨rfl, .inr (.inl ⟨rfl, rfl, by decide, by decide⟩)⟩, .inl rfl⟩⟩

def char4Ty : QualType := .mk (.array SemTestsStructs.charTy (.fixed 4)) {} none

/-- `((char[4]){"ab"})[1]` (6.5.2.5p6, 6.7.9p14): the string step
initialises the whole array in one step, as `Step.initString` does,
`'a'`, `'b'`, the terminating null and a zero, with its 4 byte writes in
the footprint; element 1 is then `'b'`. -/
theorem lit_string_runs :
    ∃ m', Red (XL char4Ty) (.op (litN #[.string #[] #[97, 98, 0] 3]) char4Ty [.val .void [], op1 char4Ty]) (litMem char4Ty 4)
        (.op (litN ⟨[]⟩) char4Ty [.val .void (byteWrites 0 0 4)]) m' ∧
      (m'.blocks 0).map (fun blk => Mem.getBytes blk 1 1) = some [.int 98] :=
  ⟨_, .litString (n := 4) (ek := .char) (off := 0) (sty := char4Ty) (b := 0) (blk := litBlk char4Ty 4 (fun _ => .undef))
      (fp := []) rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide)
      ⟨1, rfl, aligned_of _ 0 _ _ _ rfl (by decide) (by decide)⟩ slots_nil, by decide⟩

/-- `struct tw { char tag; int w[2]; }` (`w` at offset 4), and the
literal's block after the store of `tag = 'x'` (byte 0). -/
def twComp : Composite :=
  { tag := some "tw", isUnion := false,
    members := #[{ name := some "tag", type := SemTestsStructs.charTy, offset := 0, align := 1 },
      { name := some "w", type := int2Ty, offset := 4, align := 4 }],
    size := 12, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def LT : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ SemTestsStructs.P with composites := #[twComp] }] }
def twTy : QualType := .mk (.composite 0) {} none
def XT : Ctx := { L := LT, act := actOf twTy }
def twBlk : Block := litBlk twTy 12 (fun j => if j = 0 then .int 120 else .undef) true LT
def twMem : Mem :=
  { blocks := fun b => if b = 0 then some twBlk else none, next := 1, clock := 1, retMasks := [],
    vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `(struct tw){.tag = 'x', .w = L"a"}`, the string step of `w`: a wide
string into an aligned member at a nonzero offset (4). It writes the
units `L'a'`, 97, and the terminating null, 4 bytes each, at bytes 4 to
11, with those 8 byte writes in the footprint, and leaves `tag` (byte 0)
as it was. -/
theorem lit_wstring_member_runs :
    ∃ m', Red XT (.op (litN #[.string #[.member 0 1] #[97, 0] 2]) twTy [.val .void [], litOpen litName twTy]) twMem
        (.op (litN ⟨[]⟩) twTy [.val .void (byteWrites 0 4 8)]) m' ∧
      (m'.blocks 0).map (fun blk => Mem.getBytes blk 0 12) =
        some [.int 120, .undef, .undef, .undef, .int 97, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0] :=
  ⟨_, .litString (n := 2) (ek := .int) (off := 4) (sty := int2Ty) (b := 0) (blk := twBlk)
      (fp := []) rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide)
      ⟨4, rfl, aligned_of _ 0 _ _ _ rfl (by decide) (by decide)⟩ slots_nil, by decide⟩

/-- A structure with a `const` member, `struct { const int c; }`, the
literal's type not `const` itself. -/
def cmComp : Composite :=
  { tag := none, isUnion := false,
    members := #[{ name := some "c", type := constIntTy, offset := 0, align := 4 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def LC : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ SemTestsStructs.P with composites := #[cmComp] }] }
def cmTy : QualType := .mk (.composite 0) {} none
def XC : Ctx := { L := LC, act := actOf cmTy }

/-- A literal with a `const` member, not `const` itself, has no start:
a refusal kept until the intake lifts #222's refusal of `const` members
(`ConstPart`; the member's bits are read-only by the block's type,
`Block.ConstAt`). Outside the domain: stuck. -/
theorem lit_const_member_stuck (steps : Array InitStep) (m : Mem) :
    ¬ ∃ r' m', Red XC (litSrc cmTy steps) m r' m' := by
  rintro ⟨r', m', h⟩
  have e : XC.act.localVar litName = some (lvOf cmTy) := rfl
  cases h with
  | unfold hk => cases hk
  | vmUnfold hk => cases hk
  | litStart _ hl hc => rw [e] at hl; cases hl; cases hc
  | litStartAgg _ hl _ _ hc =>
    rw [e] at hl; cases hl
    rcases hc with hc | hc
    · cases hc
    · exact hc (.member (i := 0) rfl (.qual rfl))

/-- A store the semantics cannot make, here of a whole structure value
(no access, `accessOf`; also an `_Atomic` member's), is never picked:
the literal is stuck, not undefined. -/
theorem lit_no_access_stuck (e : Ast.Expr) :
    ¬ ∃ r' m', Red (XL ptTy) (.op (litN #[.store #[] e]) ptTy [.val .void [], op1 ptTy]) (litMem ptTy 16) r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift hl => simp [liftThrough, litN] at hl
  | @litPick x steps hs ty fp m lv path e' off sty i hl hst _ hal hsub hv =>
    have el : (XL ptTy).act.localVar litName = some (lvOf ptTy) := rfl
    rw [el] at hl; cases hl
    rcases i with _ | i <;> simp at hst
    obtain ⟨rfl, rfl⟩ := hst
    simp [subobject, lvOf] at hsub
    obtain ⟨h1, h2⟩ := hsub
    subst h1 h2
    obtain ⟨c, al, hacc, -⟩ := hal 0 rfl
    cases hacc
  | litZero _ _ hs => simp at hs
  | litZeroAgg _ _ hs => simp at hs
  | litString _ _ hs => simp at hs
  | @litPickBF x steps hs ty fp m lv path e' off bf i hl hst _ hbf =>
    have el : (XL ptTy).act.localVar litName = some _ := rfl
    rw [el] at hl; cases hl
    rcases i with _ | i <;> simp at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact bfNone hbf rfl
  | litZeroBF _ _ hs => simp at hs

/-- A structure with a volatile member, `struct { volatile int v; }`, and
a packed structure, `struct __attribute__((packed)) { char c; int x; }`
(`x` at offset 1). -/
def vmComp : Composite :=
  { tag := some "vm", isUnion := false,
    members := #[{ name := some "v", type := volIntTy, offset := 0, align := 4 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def pkComp : Composite :=
  { tag := some "pk", isUnion := false,
    members := #[{ name := some "c", type := SemTestsStructs.charTy, offset := 0, align := 1 },
      { name := some "x", type := intTy, offset := 1, align := 1 }],
    size := 5, align := 1, complete := true, hasFlexibleArray := false, packed := true }

/-- A packed structure with a wide-character array,
`struct __attribute__((packed)) { char c; int y[2]; }` (`y` at offset 1;
`wchar_t` is `int`). -/
def pkwComp : Composite :=
  { tag := some "pkw", isUnion := false,
    members := #[{ name := some "c", type := SemTestsStructs.charTy, offset := 0, align := 1 },
      { name := some "y", type := int2Ty, offset := 1, align := 1 }],
    size := 9, align := 1, complete := true, hasFlexibleArray := false, packed := true }

/-- A packed union, `union __attribute__((packed)) { char c; int i; }`
(alignment 1). -/
def pkuComp : Composite :=
  { tag := some "pku", isUnion := true,
    members := #[{ name := some "c", type := SemTestsStructs.charTy, offset := 0, align := 1 },
      { name := some "i", type := intTy, offset := 0, align := 1 }],
    size := 4, align := 1, complete := true, hasFlexibleArray := false, packed := true }

/-- A structure with a bit-field, `struct { int a : 3; int b; }`. -/
def bfsComp : Composite :=
  { tag := some "bfs", isUnion := false,
    members := #[{ name := some "a", type := intTy, offset := 0, bitField := SemTestsStructs.bf3, align := 4 },
      { name := some "b", type := intTy, offset := 4, align := 4 }],
    size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def LV : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ SemTestsStructs.P with composites := #[vmComp, pkComp, pkwComp, pkuComp, famComp, bfsComp] }] }
def vmTy : QualType := .mk (.composite 0) {} none
def pkTy : QualType := .mk (.composite 1) {} none
def pkwTy : QualType := .mk (.composite 2) {} none
def pkuTy : QualType := .mk (.composite 3) {} none
def famTy : QualType := .mk (.composite 4) {} none
def bfsTy : QualType := .mk (.composite 5) {} none

def XV (ty : QualType) : Ctx :=
  { L := LV, act := { actOf ty with body := { params := #[], locals := #[{ lvOf ty with align := 1 }], body := .null } } }

/-- A literal with a volatile member (at any depth: `hasVolatile` alone
does not look into members) has no start: outside the domain, stuck. -/
theorem lit_volatile_member_stuck (steps : Array InitStep) (m : Mem) :
    ¬ RedInSlice T (litSrc vmTy steps) ∧ ¬ ∃ r' m', Red (XV vmTy) (litSrc vmTy steps) m r' m' := by
  refine ⟨by simp [RedInSlice, litSrc], ?_⟩
  rintro ⟨r', m', h⟩
  have e : (XV vmTy).act.localVar litName = some { lvOf vmTy with align := 1 } := rfl
  cases h with
  | unfold hk => cases hk
  | vmUnfold hk => cases hk
  | litStart _ hl hc => rw [e] at hl; cases hl; cases hc
  | litStartAgg _ hl _ hv =>
    rw [e] at hl; cases hl
    exact hv (.member (i := 0) rfl (.qual rfl))

/-- A literal of a packed union, `((union pku){.c = 1}).i`, has no
start, though its one store, into `c`, is aligned: `i` may be misplaced
for `int` (`MisalignedPart`: the union's alignment, 1, is not `int`'s),
so the later load of `i` could not be made, and the literal is stuck
(outside the domain), not undefined at that load. -/
theorem lit_packed_union_stuck (m : Mem) :
    ¬ ∃ r' m', Red (XV pkuTy) (litSrc pkuTy #[.store #[.member 3 0] seven]) m r' m' := by
  rintro ⟨r', m', h⟩
  have e : (XV pkuTy).act.localVar litName = some { lvOf pkuTy with align := 1 } := rfl
  cases h with
  | unfold hk => cases hk
  | vmUnfold hk => cases hk
  | litStart _ hl hc => rw [e] at hl; cases hl; cases hc
  | litStartAgg _ hl _ _ _ _ _ _ _ hm =>
    rw [e] at hl; cases hl
    exact hm (.here (i := 1) rfl rfl rfl rfl (.inr (by decide)))

/-- A literal whose first store assigns a GNU range designator's
temporary, which the second reads, as the frontend makes
`(int[2]){[0 ... 1] = ++i}` (`frontend_lit_range_temp`), has no start:
its evaluations taken in any order, the second store could read the
temporary before it is assigned (`RangeTemp`). Stuck, not undefined. -/
def rangeT : Ast.Expr := .mk (.var (.local "__range.1")) intTy .lvalue default

theorem lit_range_temp_stuck (v : Ast.Expr) (m : Mem) :
    ¬ ∃ r' m', Red (XL int2Ty) (litSrc int2Ty #[.store #[.element 0] (ex (.assign rangeT v)),
      .store #[.element 1] (ex (.conv .lvalue rangeT false false))]) m r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | unfold hk => cases hk
  | vmUnfold hk => cases hk
  | litStart _ _ _ _ hr => exact hr ⟨0, _, "__range.1", _, _, _, v, _, _, _, rfl, by simp⟩
  | litStartAgg _ hl hc => cases hl; cases hc

/-- A literal of a structure with a flexible array member,
`(struct S){1}` with `struct S { int n; int tail[]; }`, has no start
(`FlexPart`): `((struct S){1}).tail != 0` forms a pointer to the
member, which C17 6.7.2.1p18 allows although no element fits, while the
semantics' array decay needs room for one. Stuck, not undefined. -/
theorem lit_flex_stuck (m : Mem) :
    ¬ ∃ r' m', Red (XV famTy) (litSrc famTy #[.store #[.member 4 0] seven]) m r' m' := by
  rintro ⟨r', m', h⟩
  have e : (XV famTy).act.localVar litName = some { lvOf famTy with align := 1 } := rfl
  cases h with
  | unfold hk => cases hk
  | vmUnfold hk => cases hk
  | litStart _ hl hc => rw [e] at hl; cases hl; cases hc
  | litStartAgg _ hl _ _ _ _ _ _ _ _ _ hf =>
    rw [e] at hl; cases hl
    exact hf (.here rfl rfl)

/-- A packed literal's block, of type `t` and `size` bytes, one byte
aligned: `struct pk` (5 bytes) and `struct pkw` (9). -/
def pkMemOf (t : QualType) (size : Nat) : Mem :=
  SemTests.mem1 (SemTests.blk0 (LV.declTy 0 t) size 1 (.object true) .unit none false)
def pkMem : Mem := pkMemOf pkTy 5
def pkwMem : Mem := pkMemOf pkwTy 9

/-- The store to `x`, at offset 1 of a packed literal, is never picked:
the `int` access there is misaligned in a placement of the block (at 8),
so `Red.litStore` could not make it. Packed layouts are outside the
domain, so the literal is stuck, not undefined. -/
theorem lit_packed_stuck (e : Ast.Expr) :
    ¬ RedInSlice T (.op (litN #[.store #[.member 1 1] e]) pkTy [.val .void [], litOpen litName pkTy]) ∧
      ¬ ∃ r' m', Red (XV pkTy) (.op (litN #[.store #[.member 1 1] e]) pkTy [.val .void [], litOpen litName pkTy])
        pkMem r' m' := by
  refine ⟨by simp [RedInSlice, NodeInSlice, litN], ?_⟩
  rintro ⟨r', m', h⟩
  have el : (XV pkTy).act.localVar litName = some { lvOf pkTy with align := 1 } := rfl
  cases h with
  | pendLift hl => simp [liftThrough, litN] at hl
  | @litPick x steps hs ty fp m lv path e' off sty i hl hst _ hal hsub hv =>
    rw [el] at hl; cases hl
    rcases i with _ | i <;> simp at hst
    obtain ⟨rfl, rfl⟩ := hst
    have es : subobject (XV pkTy).L.target ((XV pkTy).L.comps (XV pkTy).act.unit) pkTy [.member 1 1] =
        some (1, intTy) := rfl
    simp only [lvOf] at hsub
    rw [es] at hsub; cases hsub
    obtain ⟨c, al, hacc, ha⟩ := hal 0 rfl
    have e2 : accessOf (XV pkTy).L.target intTy = some (.int 4 true, 4) := rfl
    rw [e2] at hacc; cases hacc
    have ha := ha (fun _ => 8)
      (SemTests.placement_one _ 8 (by decide) (by decide) (by decide) (by simp [SemTests.blk0]))
    simp [Mem.locOf] at ha
  | litZero _ _ hs => simp at hs
  | litZeroAgg _ _ hs => simp at hs
  | litString _ _ hs => simp at hs
  | @litPickBF x steps hs ty fp m lv path e' off bf i hl hst _ hbf =>
    have el : (XV pkTy).act.localVar litName = some _ := rfl
    rw [el] at hl; cases hl
    rcases i with _ | i <;> simp at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact bfNone hbf rfl
  | litZeroBF _ _ hs => simp at hs

/-- The zero step of `x`, at offset 1 of the packed literal (`x` left
out of the list, as in `(struct pk){.c = 1}`), is not taken either: the
`int` there is misaligned in a placement of the block (at 8), as for a
store (`lit_packed_stuck`), so the literal is stuck, not zeroed and
then undefined at a later load of `x`. -/
theorem lit_packed_zero_stuck :
    ¬ RedInSlice T (.op (litN #[.zero #[.member 1 1]]) pkTy [.val .void [], litOpen litName pkTy]) ∧
      ¬ ∃ r' m', Red (XV pkTy) (.op (litN #[.zero #[.member 1 1]]) pkTy [.val .void [], litOpen litName pkTy])
        pkMem r' m' := by
  refine ⟨by simp [RedInSlice, NodeInSlice, litN], ?_⟩
  rintro ⟨r', m', h⟩
  have es : subobject (XV pkTy).L.target ((XV pkTy).L.comps (XV pkTy).act.unit) pkTy [.member 1 1] =
      some (1, intTy) := rfl
  have el : (XV pkTy).act.localVar litName = some { lvOf pkTy with align := 1 } := rfl
  cases h with
  | pendLift hl => simp [liftThrough, litN] at hl
  | @litPick x steps hs ty fp m lv path e' off sty i _ hst => rcases i with _ | i <;> simp at hst
  | litZero hb hl hs hsub _ _ _ _ _ _ ha =>
    rw [el] at hl; cases hl
    simp at hs; obtain ⟨rfl, rfl⟩ := hs
    simp only [lvOf] at hsub
    rw [es] at hsub; cases hsub
    simp [XV, actOf] at hb; subst hb
    obtain ⟨al, hal, ha⟩ := ha
    have e2 : objAlign (XV pkTy).L.target ((XV pkTy).L.comps (XV pkTy).act.unit) intTy.ty = some 4 := rfl
    rw [e2] at hal; cases hal
    have ha := ha (fun _ => 8)
      (SemTests.placement_one _ 8 (by decide) (by decide) (by decide) (by simp [SemTests.blk0]))
    simp [Mem.locOf] at ha
  | litZeroAgg _ hl hs hsub _ _ _ _ _ hc =>
    rw [el] at hl; cases hl
    simp at hs; obtain ⟨rfl, rfl⟩ := hs
    simp only [lvOf] at hsub
    rw [es] at hsub; cases hsub
    cases hc
  | litString _ _ hs => simp at hs
  | @litPickBF x steps hs ty fp m lv path e' off bf i _ hst => rcases i with _ | i <;> simp at hst
  | litZeroBF _ hl hs hbf =>
    rw [el] at hl; cases hl
    simp at hs; obtain ⟨rfl, rfl⟩ := hs
    exact bfNone hbf rfl

/-- The string step of `y`, a wide-character array at offset 1 of a
packed literal (`(struct pkw){.y = L"a"}`), is not taken: the `int`
elements there are misaligned in a placement of the block (at 8), as for
a store or a zero step, so the literal is stuck, not initialised and then
undefined at a later access to `y`. -/
theorem lit_packed_wstring_stuck :
    ¬ RedInSlice T (.op (litN #[.string #[.member 2 1] #[97, 0] 2]) pkwTy [.val .void [], litOpen litName pkwTy]) ∧
      ¬ ∃ r' m', Red (XV pkwTy) (.op (litN #[.string #[.member 2 1] #[97, 0] 2]) pkwTy
        [.val .void [], litOpen litName pkwTy]) pkwMem r' m' := by
  refine ⟨by simp [RedInSlice, NodeInSlice, litN], ?_⟩
  rintro ⟨r', m', h⟩
  have es : subobject (XV pkwTy).L.target ((XV pkwTy).L.comps (XV pkwTy).act.unit) pkwTy [.member 2 1] =
      some (1, int2Ty) := rfl
  have el : (XV pkwTy).act.localVar litName = some { lvOf pkwTy with align := 1 } := rfl
  cases h with
  | pendLift hl => simp [liftThrough, litN] at hl
  | @litPick x steps hs ty fp m lv path e' off sty i _ hst => rcases i with _ | i <;> simp at hst
  | litZero _ _ hs => simp at hs
  | litZeroAgg _ _ hs => simp at hs
  | litString hb hl hs hsub _ _ _ _ _ _ _ _ ha =>
    rw [el] at hl; cases hl
    simp at hs; obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hs
    simp only [lvOf] at hsub
    rw [es] at hsub; cases hsub
    simp [XV, actOf] at hb; subst hb
    obtain ⟨al, hal, ha⟩ := ha
    have e2 : objAlign (XV pkwTy).L.target ((XV pkwTy).L.comps (XV pkwTy).act.unit) int2Ty.ty = some 4 := rfl
    rw [e2] at hal; cases hal
    have ha := ha (fun _ => 8)
      (SemTests.placement_one _ 8 (by decide) (by decide) (by decide) (by simp [SemTests.blk0]))
    simp [Mem.locOf] at ha
  | @litPickBF x steps hs ty fp m lv path e' off bf i _ hst => rcases i with _ | i <;> simp at hst
  | litZeroBF _ _ hs => simp at hs

/-- `x` of `actF`, block 0, holding `bytes`: an `int` of `SemTestsR1.LU`
(`SemTestsJump.lvx`, 4-aligned). -/
def xBlk (bytes : Nat → AByte) : Block := litBlk intTy 4 bytes true SemTestsR1.LU 4

/-- `x` fresh in block 0, and block 1 an `int`. -/
def xMem : Mem := memOf (xBlk fun _ => .undef) SemTestsR1.LU

/-- The memory after `x` is initialised with `v`. -/
def xInit (v : Int) : Mem :=
  (xMem.commit (.blk 0 0) true).update 0 (Mem.setBytes (xBlk fun _ => .undef) 0 ((bytesOfInt 4 v).map .int))

/-- C17 6.5.2.5p15 (EXAMPLE 8: `again: q = p, p = &((struct s){ j++ });
if (j < 2) goto again; return p == q && q->i == 1;`), with an `int`
literal `x` in block 0 of the activation `actF`: the backward `goto`
keeps block 0 (`SemTestsJump.goto_back_keeps`), so evaluating the
literal again stores its new value (here `2`, over the earlier `1`) into
the same object, and both evaluations designate block 0 (`litDone`),
so `p == q` and `q` sees the new value. -/
theorem lit_goto_same_object (E : EnvSpec) (log : List Event) (stk : List Frame) (m : Mem) (e : Ast.Expr) :
    Step SemTestsR1.LU E log (.stmt (.goto "B") kOuter actF stk m) none
      (.stmt (.label "B" sx) (.seq [inner, .goto "L"] (.endBlock [0] (.endBlock [] .stop))) actF stk m) ∧
    (∃ m', Red ⟨SemTestsR1.LU, actF⟩ (.op (.compoundLit "x" #[.store #[] e]) intTy [.val .void [], .val (.int 2) []])
        (xInit 1) (.op (.compoundLit "x" ⟨[]⟩) intTy [.val .void [⟨true, 0, 0, 4, true, false, false, .plain⟩]]) m' ∧
      (m'.blocks 0).map (fun blk => Mem.getBytes blk 0 4) = some ((bytesOfInt 4 2).map .int)) ∧
    ∀ fp m, Red ⟨SemTestsR1.LU, actF⟩ (.op (.compoundLit "x" ⟨[]⟩) intTy [.val .void fp]) m (.loc (.blk 0 0) fp) m := by
  have hb : (xInit 1).blocks 0 = some (Mem.setBytes (xBlk fun _ => .undef) 0 ((bytesOfInt 4 1).map .int)) := by
    simp [xInit, Mem.update, Mem.commit]
  refine ⟨SemTestsJump.goto_back_keeps log E stk m,
    ⟨_, .litStore (c := .int 4 true) (al := 4) rfl rfl rfl rfl rfl rfl
      (.mk (.blk hb rfl rfl (by decide) (aligned_of _ 0 _ 0 4 hb (by decide) (by decide))) hb rfl) slots_nil, ?_⟩,
    fun _ _ => .litDone rfl⟩
  simp [Mem.update, Mem.commit]
  decide

/-- The memory after the first evaluation of `p15Lit` stores 0. -/
def init0 : Mem := xInit 0

/-- The literal of C17 6.5.2.5p15 (EXAMPLE 8), `(struct s){ j++ }`, here
of `int`, the object `x` of `actF` (block 0): one store of `e`. -/
def p15Lit (e : Ast.Expr) : ExprNode := .compoundLit "x" #[.store #[] e]

/-- C17 6.5.2.5p15 run through: `again: q = p, p = &((struct s){ j++ });
if (j < 2) goto again;`. The first evaluation starts over the fresh
object, stores `0` (the value of `j++`) and designates block 0 (`q`'s
next value); the backward `goto` keeps block 0
(`SemTestsJump.goto_back_keeps`); the second evaluation starts again over
the initialised object, stores `1` into
the same block and designates it again (`p`). So `p == q` (both
`.blk 0 0`) and `q->i == 1`. -/
theorem lit_p15_twice (E : EnvSpec) (log : List Event) (stk : List Frame) (e : Ast.Expr)
    (he : ∀ l r ty cat loc, e ≠ .mk (.assign l r) ty cat loc) :
    let X : Ctx := ⟨SemTestsR1.LU, actF⟩
    let w : Touch := ⟨true, 0, 0, 4, true, false, false, .plain⟩
    let o : RExpr := litOpen "x" intTy
    -- the first evaluation
    Red X (.src (.mk (p15Lit e) intTy .lvalue default)) xMem (.op (p15Lit e) intTy [.val .void [], o]) xMem ∧
    Red X (.op (p15Lit e) intTy [.val .void [], o]) xMem
      (.op (p15Lit e) intTy [.seqd (.compoundLit "x" ⟨[.store #[] e]⟩) intTy [] (.src e), o]) xMem ∧
    Red X (.seqd (.compoundLit "x" ⟨[.store #[] e]⟩) intTy [] (.val (.int 0) [])) xMem
      (.op (.compoundLit "x" ⟨[.store #[] e]⟩) intTy [.val (.int 0) []]) xMem ∧
    Red X (.op (p15Lit e) intTy [.op (.compoundLit "x" ⟨[.store #[] e]⟩) intTy [.val (.int 0) []], o]) xMem
      (.op (p15Lit e) intTy [.val .void [], .val (.int 0) []]) xMem ∧
    Red X (.op (p15Lit e) intTy [.val .void [], .val (.int 0) []]) xMem
      (.op (.compoundLit "x" ⟨[]⟩) intTy [.val .void [w]]) init0 ∧
    Red X (.op (.compoundLit "x" ⟨[]⟩) intTy [.val .void [w]]) init0 (.loc (.blk 0 0) [w]) init0 ∧
    -- the jump back
    Step SemTestsR1.LU E log (.stmt (.goto "B") kOuter actF stk init0) none
      (.stmt (.label "B" sx) (.seq [inner, .goto "L"] (.endBlock [0] (.endBlock [] .stop))) actF stk init0) ∧
    -- the second evaluation (its evaluation and hold as the first's)
    Red X (.src (.mk (p15Lit e) intTy .lvalue default)) init0 (.op (p15Lit e) intTy [.val .void [], o]) init0 ∧
    Red X (.op (p15Lit e) intTy [.val .void [], o]) init0
      (.op (p15Lit e) intTy [.seqd (.compoundLit "x" ⟨[.store #[] e]⟩) intTy [] (.src e), o]) init0 ∧
    ∃ m₂, Red X (.op (p15Lit e) intTy [.val .void [], .val (.int 1) []]) init0
        (.op (.compoundLit "x" ⟨[]⟩) intTy [.val .void [w]]) m₂ ∧
      (m₂.blocks 0).map (fun blk => Mem.getBytes blk 0 4) = some ((bytesOfInt 4 1).map .int) ∧
      Red X (.op (.compoundLit "x" ⟨[]⟩) intTy [.val .void [w]]) m₂ (.loc (.blk 0 0) [w]) m₂ := by
  intro X w o
  have hb : init0.blocks 0 = some (Mem.setBytes (xBlk fun _ => .undef) 0 ((bytesOfInt 4 0).map .int)) := by
    simp [init0, xInit, Mem.update, Mem.commit]
  have hal0 : Mem.Aligned xMem (.blk 0 0) 4 := aligned_of _ 0 _ 0 4 rfl (by decide) (by decide)
  have pa : ∀ m, Mem.Aligned m (.blk 0 0) 4 → ∀ b, X.act.locals "x" = some b →
      ∃ c al, accessOf X.L.target intTy = some (c, al) ∧ Mem.Aligned m (.blk b 0) al := by
    intro m h b hb'
    simp [X, actF] at hb'; subst hb'
    exact ⟨_, _, rfl, h⟩
  have hal1 : Mem.Aligned init0 (.blk 0 0) 4 := aligned_of _ 0 _ 0 4 hb (by decide) (by decide)
  refine ⟨.litStart rfl rfl rfl (noVol_int _) (noRange1 _ fun _ _ h => by cases h; exact he),
    .litPick (i := 0) rfl rfl rfl (pa _ hal0) rfl rfl (slots_open slots_nil) (fun _ => rfl),
    .litEval, hold1,
    .litStore (c := .int 4 true) (al := 4) rfl rfl rfl rfl rfl rfl (.mk (.blk rfl rfl rfl (by decide) hal0) rfl rfl)
      slots_nil,
    .litDone rfl,
    SemTestsJump.goto_back_keeps log E stk init0,
    .litStart rfl rfl rfl (noVol_int _) (noRange1 _ fun _ _ h => by cases h; exact he),
    .litPick (i := 0) rfl rfl rfl (pa _ hal1) rfl rfl (slots_open slots_nil) (fun _ => rfl),
    _, .litStore (c := .int 4 true) (al := 4) rfl rfl rfl rfl rfl rfl
      (.mk (.blk hb rfl rfl (by decide) hal1) hb rfl) slots_nil, ?_, .litDone rfl⟩
  simp [Mem.update, Mem.commit]
  decide

/-- The literal's block after an earlier evaluation: no byte of block 0
is indeterminate any more. -/
def oldMem (ty : QualType) (size : Nat) (L : Linked := LS) (al : Nat := 8) : Mem :=
  memOf (litBlk ty size (fun _ => .int 1) true L al) L

/-- **A literal evaluated again** in its object's lifetime with more
than one step, as `(int[2]){a, b}` in a loop's controlling expression
(the frontend puts it in the block around the loop,
`frontend_lit_loop_header_block`) on the second test, starts over the
earlier instance's bytes (`oldMem`) with every step pending: its writes
are made in list order whatever the order of its evaluations
(`lit_write_waits`), so an evaluation that reads the earlier instance
through a pointer sees its values until each write, as C17 6.7.9p19
and p23 allow. -/
theorem lit_reeval_multi_starts (a b : Ast.Expr) (ha : ∀ l r ty cat loc, a ≠ .mk (.assign l r) ty cat loc)
    (hb : ∀ l r ty cat loc, b ≠ .mk (.assign l r) ty cat loc) :
    Red (XL int2Ty) (litSrc int2Ty #[stA a, stB b]) (oldMem int2Ty 8)
      (.op (litN #[stA a, stB b]) int2Ty [.val .void [], op1 int2Ty, op1 int2Ty]) (oldMem int2Ty 8) :=
  .litStart rfl rfl rfl (noVol_int2 _) (noRange _ fun st hm p e hst => by
    simp at hm
    rcases hm with rfl | rfl <;> cases hst <;> assumption)

/-- The first write of that literal, of `a`'s held value into element 0,
leaves element 1 with the earlier instance's bytes until its own write. -/
theorem lit_reeval_keeps_later (a b : Ast.Expr) :
    ∃ m', Red (XL int2Ty) (.op (litN #[stA a, stB b]) int2Ty [.val .void [], .val (.int 5) [], op1 int2Ty]) (oldMem int2Ty 8)
        (.op (litN ⟨[stB b]⟩) int2Ty [.val .void [⟨true, 0, 0, 4, true, false, false, .plain⟩], op1 int2Ty]) m' ∧
      (m'.blocks 0).map (fun blk => Mem.getBytes blk 4 4) = some (List.replicate 4 (.int 1)) :=
  ⟨_, .litStore (c := .int 4 true) (al := 4) rfl rfl rfl rfl rfl rfl
      (.mk (.blk (blk := litBlk int2Ty 8 (fun _ => .int 1)) rfl rfl rfl (by decide)
        (aligned_of _ 0 (litBlk int2Ty 8 (fun _ => .int 1)) 0 4 rfl (by decide) (by decide))) rfl rfl)
      (slots_open slots_nil), by simp [Mem.update, Mem.commit, oldMem, memOf]; decide⟩

def char2Ty : QualType := .mk (.array SemTestsStructs.charTy (.fixed 2)) {} none

/-- `while (((char[2]){"a"})[0] && n < 2) ++n;` (strict C17): the
literal in the loop's condition is evaluated again in its object's
lifetime, over its earlier bytes (`oldMem`): it starts again, and its
string step initialises it again. -/
theorem lit_reeval_string_runs :
    Red (XL char2Ty) (litSrc char2Ty #[.string #[] #[97, 0] 2]) (oldMem char2Ty 2)
        (.op (litN #[.string #[] #[97, 0] 2]) char2Ty [.val .void [], op1 char2Ty]) (oldMem char2Ty 2) ∧
      ∃ m', Red (XL char2Ty) (.op (litN #[.string #[] #[97, 0] 2]) char2Ty [.val .void [], op1 char2Ty]) (oldMem char2Ty 2)
        (.op (litN ⟨[]⟩) char2Ty [.val .void (byteWrites 0 0 2)]) m' :=
  ⟨.litStart rfl rfl rfl
      (fun h => by cases h with | qual h => cases h | elem h => cases h with | qual h => cases h)
      (noRange1 _ fun _ _ h => by cases h),
    _, .litString (n := 2) (ek := .char) (off := 0) (sty := char2Ty) (b := 0) (blk := litBlk char2Ty 2 (fun _ => .int 1))
      (fp := []) rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide)
      ⟨1, rfl, aligned_of _ 0 _ _ _ rfl (by decide) (by decide)⟩ slots_nil⟩

/-- `struct s { int i; }`, of C17 6.5.2.5p15 (EXAMPLE 8), and `union U {
int i; long l; }` (8 bytes). -/
def sComp : Composite :=
  { tag := some "s", isUnion := false,
    members := #[{ name := some "i", type := intTy, offset := 0, align := 4 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def ulComp : Composite :=
  { tag := some "U", isUnion := true,
    members := #[{ name := some "i", type := intTy, offset := 0, align := 4 },
      { name := some "l", type := SemTestsStructs.longTy, offset := 0, align := 8 }],
    size := 8, align := 8, complete := true, hasFlexibleArray := false, packed := false }

def LSs : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ SemTestsStructs.P with composites := #[sComp, ulComp] }] }
def sTy : QualType := .mk (.composite 0) {} none
def ulTy : QualType := .mk (.composite 1) {} none
def XS : Ctx := { L := LSs, act := actOf sTy }
def XU : Ctx := { L := LSs, act := actOf ulTy }

theorem noVol_long (cs : Array Composite) : ¬ VolPart cs SemTestsStructs.longTy := by
  intro h; cases h with | qual h => cases h

theorem noVol_u : ¬ VolPart (XU.L.comps XU.act.unit) ulTy := by
  intro h
  cases h with
  | qual h => cases h
  | member hm hv =>
    rename_i i mb
    rcases i with _ | _ | i
    · cases hm; exact noVol_int _ hv
    · cases hm; exact noVol_long _ hv
    · cases hm

theorem noConst_u : ¬ ConstPart (XU.L.comps XU.act.unit) ulTy := by
  intro h
  cases h with
  | qual h => cases h
  | member hm hv =>
    rename_i i mb
    rcases i with _ | _ | i
    · cases hm; cases hv with | qual h => cases h
    · cases hm; cases hv with | qual h => cases h
    · cases hm

theorem noFlex_u : ¬ FlexPart (XU.L.comps XU.act.unit) ulTy := by
  intro h
  cases h with
  | here hd hf => cases hd; cases hf
  | member hm hv =>
    rename_i i mb
    rcases i with _ | _ | i
    · cases hm; cases hv
    · cases hm; cases hv
    · cases hm

theorem noMis_u : ¬ MisalignedPart XU.L.target (XU.L.comps XU.act.unit) ulTy := by
  intro h
  cases h with
  | @here _ _ _ d i mb al hd hm _ hal hne =>
    have e : (XU.L.comps XU.act.unit)[1]? = some ulComp := rfl
    rw [e] at hd; cases hd
    rcases i with _ | _ | i
    · simp [ulComp] at hm; subst hm
      have e2 : objAlign XU.L.target (XU.L.comps XU.act.unit) intTy.ty = some 4 := rfl
      rw [e2] at hal; cases hal
      revert hne; decide
    · simp [ulComp] at hm; subst hm
      have e2 : objAlign XU.L.target (XU.L.comps XU.act.unit) SemTestsStructs.longTy.ty = some 8 := rfl
      rw [e2] at hal; cases hal
      revert hne; decide
    · simp [ulComp] at hm
  | member hm hv =>
    rename_i i mb
    rcases i with _ | _ | i
    · cases hm; cases hv
    · cases hm; cases hv
    · cases hm

/-- A union literal evaluated again whose one store does not cover the
object, `(union U){.i = 7}` (the frontend's one 4-byte store into an
8-byte object, `frontend_lit_single_steps`), starts over the earlier
instance's bytes: the bytes of `l` beyond `i`, determinate, keep their
values (unspecified values, 6.2.6.1p7), and only indeterminate bytes no
step initialises are set to zero. -/
theorem lit_reeval_partial_starts :
    ∃ m', Red XU (litSrc ulTy #[.store #[.member 1 0] seven]) (oldMem ulTy 8 LSs)
        (.op (litN #[.store #[.member 1 0] seven]) ulTy [.val .void [], litOpen litName ulTy]) m' ∧
      (m'.blocks 0).map (fun blk => Mem.getBytes blk 4 4) = some (List.replicate 4 (.int 1)) :=
  ⟨_, .litStartAgg (n := 8) (blk := litBlk ulTy 8 (fun _ => .int 1) true LSs) rfl rfl rfl noVol_u (.inr noConst_u) rfl rfl rfl
      (by decide) noMis_u (noRange1 _ fun _ _ h => by cases h; exact noAssign_seven) noFlex_u,
    by simp [Mem.update, oldMem, memOf]; decide⟩

/-- `(int[2]){}` is one zero step over the whole array (`.zero #[]`); it
starts again on a re-evaluation, here over the earlier
instance's bytes (`oldMem int2Ty 8`), and the zero step writes all 8 bytes in the
footprint, byte by byte: the footprint `lit_zero_array_alias` finds in
conflict with an unsequenced read of `p[1]` through a pointer to that
instance (`p = (int[2]){} + (p ? p[1] : 0)` reached again by a backward
`goto`). -/
theorem lit_reeval_zero_runs :
    Red (XL int2Ty) (litSrc int2Ty #[.zero #[]]) (oldMem int2Ty 8) (.op (litN #[.zero #[]]) int2Ty [.val .void [], op1 int2Ty])
        (oldMem int2Ty 8) ∧
      Red (XL int2Ty) (.op (litN #[.zero #[]]) int2Ty [.val .void [], op1 int2Ty]) (oldMem int2Ty 8)
        (.op (litN ⟨[]⟩) int2Ty [.val .void (byteWrites 0 0 8)])
        ((oldMem int2Ty 8).update 0 (Mem.setBytes (litBlk int2Ty 8 (fun _ => .int 1)) 0 (List.replicate 8 (.int 0)))) :=
  ⟨.litStart rfl rfl rfl (noVol_int2 _) (noRange1 _ fun _ _ h => by cases h),
    .litZero (n := 8) (off := 0) (sty := int2Ty) (fp := []) (b := 0) (blk := litBlk int2Ty 8 (fun _ => .int 1))
      rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl ⟨4, rfl, aligned_of _ 0 _ _ _ rfl (by decide) (by decide)⟩
      slots_nil⟩

theorem noVol_s : ¬ VolPart (XS.L.comps XS.act.unit) sTy := by
  intro h
  cases h with
  | qual h => cases h
  | member hm hv =>
    rename_i i mb
    rcases i with _ | i
    · cases hm; exact noVol_int _ hv
    · cases hm

theorem noConst_s : ¬ ConstPart (XS.L.comps XS.act.unit) sTy := by
  intro h
  cases h with
  | qual h => cases h
  | member hm hv =>
    rename_i i mb
    rcases i with _ | i
    · cases hm; cases hv with | qual h => cases h
    · cases hm

theorem noFlex_s : ¬ FlexPart (XS.L.comps XS.act.unit) sTy := by
  intro h
  cases h with
  | here hd hf => cases hd; cases hf
  | member hm hv =>
    rename_i i mb
    rcases i with _ | i
    · cases hm; cases hv
    · cases hm

theorem noMis_s : ¬ MisalignedPart XS.L.target (XS.L.comps XS.act.unit) sTy := by
  intro h
  cases h with
  | @here _ _ _ d i mb al hd hm _ hal hne =>
    have e : (XS.L.comps XS.act.unit)[0]? = some sComp := rfl
    rw [e] at hd; cases hd
    rcases i with _ | i
    · simp [sComp] at hm; subst hm
      have e2 : objAlign XS.L.target (XS.L.comps XS.act.unit) intTy.ty = some 4 := rfl
      rw [e2] at hal; cases hal
      revert hne; decide
    · simp [sComp] at hm
  | member hm hv =>
    rename_i i mb
    rcases i with _ | i
    · cases hm; cases hv
    · cases hm

/-- C17 6.5.2.5p15 (EXAMPLE 8): `(struct s){ j++ }`, evaluated again by
the backward `goto` (its object no longer fresh, `oldMem`), starts. With `lit_goto_same_object` (the same
block, the new value stored) the example runs. -/
theorem lit_reeval_one_store (e : Ast.Expr)
    (he : ∀ l r ty cat loc, e ≠ .mk (.assign l r) ty cat loc) :
    ∃ m', Red XS (litSrc sTy #[.store #[.member 0 0] e]) (oldMem sTy 4 LSs)
      (.op (litN #[.store #[.member 0 0] e]) sTy [.val .void [], litOpen litName sTy]) m' :=
  ⟨_, .litStartAgg (n := 4) (blk := litBlk sTy 4 (fun _ => .int 1) true LSs) rfl rfl rfl noVol_s (.inr noConst_s) rfl rfl rfl
    (by decide) noMis_s (noRange1 _ fun _ _ h => by cases h; exact he) noFlex_s⟩

/-- C17 6.5.2.5p15 with its `struct s { int i; }` literal,
`(struct s){ j++ }` (the value of `j++` given): the first evaluation
starts over the fresh object (`litMem`), stores `0` into `i` and
designates block 0 (`q`'s next value); the second, over the object so
initialised (the backward `goto` keeps it, `lit_p15_twice`), starts
again (one covering store), stores `1` into the same block and
designates it (`p`): `p == q` and `q->i == 1`. -/
theorem lit_p15_struct (e : Ast.Expr)
    (he : ∀ l r ty cat loc, e ≠ .mk (.assign l r) ty cat loc) :
    ∃ m₁, Red XS (litSrc sTy #[.store #[.member 0 0] e]) (litMem sTy 4 true LSs)
        (.op (litN #[.store #[.member 0 0] e]) sTy [.val .void [], litOpen litName sTy]) m₁ ∧
    ∃ m₂, Red XS (.op (litN #[.store #[.member 0 0] e]) sTy [.val .void [], .val (.int 0) []]) m₁
        (.op (litN ⟨[]⟩) sTy [.val .void [⟨true, 0, 0, 4, true, false, false, .plain⟩]]) m₂ ∧
      Red XS (.op (litN ⟨[]⟩) sTy [.val .void [⟨true, 0, 0, 4, true, false, false, .plain⟩]]) m₂ (.loc (.blk 0 0) [⟨true, 0, 0, 4, true, false, false, .plain⟩]) m₂ ∧
    ∃ m₃, Red XS (litSrc sTy #[.store #[.member 0 0] e]) m₂
        (.op (litN #[.store #[.member 0 0] e]) sTy [.val .void [], litOpen litName sTy]) m₃ ∧
    ∃ m₄, Red XS (.op (litN #[.store #[.member 0 0] e]) sTy [.val .void [], .val (.int 1) []]) m₃
        (.op (litN ⟨[]⟩) sTy [.val .void [⟨true, 0, 0, 4, true, false, false, .plain⟩]]) m₄ ∧
      Red XS (.op (litN ⟨[]⟩) sTy [.val .void [⟨true, 0, 0, 4, true, false, false, .plain⟩]]) m₄ (.loc (.blk 0 0) [⟨true, 0, 0, 4, true, false, false, .plain⟩]) m₄ ∧
      (m₄.blocks 0).map (fun blk => Mem.getBytes blk 0 4) = some ((bytesOfInt 4 1).map .int) := by
  refine ⟨_, .litStartAgg (n := 4) (blk := litBlk sTy 4 (fun _ => .undef) true LSs) rfl rfl rfl noVol_s (.inr noConst_s) rfl rfl rfl
      (by simp [Mem.setBytes, litBlk] <;> decide) noMis_s (noRange1 _ fun _ _ h => by cases h; exact he) noFlex_s, _,
    .litStore (c := .int 4 true) (al := 4) (off := 0) rfl rfl rfl rfl rfl rfl
      (.mk (.blk rfl rfl rfl (by simp [Mem.setBytes, litBlk] <;> decide) (aligned_of _ 0 _ 0 4 rfl (by simp [Mem.setBytes, litBlk] <;> decide) (by simp [Mem.setBytes, litBlk] <;> decide))) rfl rfl)
      slots_nil,
    .litDone rfl, _,
    .litStartAgg (n := 4) rfl rfl rfl noVol_s (.inr noConst_s) rfl rfl rfl (by simp [Mem.setBytes, litBlk] <;> decide) noMis_s (noRange1 _ fun _ _ h => by cases h; exact he) noFlex_s, _,
    .litStore (c := .int 4 true) (al := 4) (off := 0) rfl rfl rfl rfl rfl rfl
      (.mk (.blk rfl rfl rfl (by simp [Mem.setBytes, litBlk] <;> decide) (aligned_of _ 0 _ 0 4 rfl (by simp [Mem.setBytes, litBlk] <;> decide) (by simp [Mem.setBytes, litBlk] <;> decide))) rfl rfl)
      slots_nil,
    .litDone rfl, ?_⟩
  have hc : ∀ j, stepsCover XS.L.target (XS.L.comps XS.act.unit) (lvOf sTy).type [.store #[.member 0 0] e] j =
      stepsCover XS.L.target (XS.L.comps XS.act.unit) (lvOf sTy).type [.store #[.member 0 0] seven] j := fun _ => rfl
  simp only [Array.toList, hc]
  simp [Mem.update, Mem.commit]
  decide

/-- C17 6.5.2.5p16 (EXAMPLE 9: a literal in a loop body is a new object
each iteration): the literal is a local of the body's block
(`frontend_lit_in_loop_block`), here block 0 of `litMem intTy 4`. The end of an
iteration's body ends its lifetime (`Step.nullEnd`: block 0 is no longer
alive, so a pointer kept from that iteration is dangling), and the next
iteration's entry into the body allocates a new block for it (block 2,
`AllocLocals`), not block 0 again. -/
theorem lit_loop_new_object (E : EnvSpec) (log : List Event) (cc : Ast.Expr) (body : Stmt) (k : Cont)
    (stk : List Frame) :
    Step LS E log (.stmt .null (.endBlock [0] (.loopWhile cc body k)) (actOf intTy) stk (litMem intTy 4)) none
        (.stmt .null (.loopWhile cc body k) (actOf intTy) stk ((litMem intTy 4).freeAll [0])) ∧
      (((litMem intTy 4).freeAll [0]).blocks 0).map Block.alive = some false ∧
      ∀ a' m' bs, AllocLocals LS (actOf intTy) ((litMem intTy 4).freeAll [0]) [litName] a' m' bs → bs = [2] := by
  refine ⟨.nullEnd, by simp [litMem, memOf, Mem.freeAll, Mem.free, Mem.update], ?_⟩
  intro a' m' bs h
  cases h with
  | cons _ _ _ h' =>
    cases h'
    simp [litMem, memOf, Mem.freeAll, Mem.free, Mem.update, Mem.alloc]

/-- The memory of the next iteration of `lit_loop_new_object`, after its
entry into the body places the literal's new object. -/
def nextMem : Mem :=
  (((litMem intTy 4).freeAll [0]).alloc 4 8 (LS.declTy (actOf intTy).unit (lvOf intTy).type) [] (.object true)
    .unit false).1

/-- C17 6.5.2.5p16 (EXAMPLE 9) across the iteration boundary: where the
next iteration's entry into the body can place the literal's object, it
allocates block 2 for it and binds the literal to block 2, and the
literal starts there over the new, indeterminate object, not over
block 0 of the iteration before. -/
theorem lit_loop_next_object (hc : ∃ pl, nextMem.Consistent pl) :
    ∃ a' bs, AllocLocals LS (actOf intTy) ((litMem intTy 4).freeAll [0]) [litName] a' nextMem bs ∧ bs = [2] ∧
      a'.locals litName = some 2 ∧
      Red ⟨LS, a'⟩ (litSrc intTy #[.store #[] seven]) nextMem
        (.op (litN #[.store #[] seven]) intTy [.val .void [], op1 intTy]) nextMem :=
  ⟨_, _, .cons rfl rfl hc .nil, rfl, by simp [Act.bind, litMem, memOf, Mem.freeAll, Mem.free, Mem.update, Mem.alloc],
    .litStart rfl rfl rfl (noVol_int _) (noRange1 _ fun _ _ h => by cases h; exact noAssign_seven)⟩

/-- The memory after initialising the `const int` literal with `7`. -/
def constInit : Mem :=
  ((litMem constIntTy 4 false).commit (.blk 0 0) true).update 0
    (Mem.setBytes (litBlk constIntTy 4 (fun _ => .undef) false) 0 ((bytesOfInt 4 7).map .int))

/-- A `const` literal (its block read-only, as `AllocLocals` makes it) is
initialised (an initialisation is no modification, 6.7.3p6), and a later
store into it has no step (`Mem.Store` needs a writable block), so is
undefined. -/
theorem lit_const_init :
    Red (XL constIntTy) (.op (litN #[st7]) constIntTy [.val .void [], .val (.int 7) []]) (litMem constIntTy 4 false)
        (.op (litN ⟨[]⟩) constIntTy [.val .void [⟨true, 0, 0, 4, true, false, false, .plain⟩]]) constInit ∧
      ∀ v b off m'', ¬ Mem.Store constInit (.int 4 true) 4 (.blk 0 0) v b off m'' := by
  refine ⟨.litStore (c := .int 4 true) (al := 4) rfl rfl rfl rfl rfl rfl
    (.mk (.blk rfl rfl rfl (by decide) (al4 _ _ false)) rfl rfl) slots_nil, ?_⟩
  rintro v b off m'' ⟨hr, hb, hw, -⟩
  cases hr with
  | blk hb' _ _ _ _ =>
    rw [hb'] at hb; cases hb
    simp [constInit, Mem.update, Mem.commit, litMem, memOf] at hb'
    subst hb'
    simp [Block.WritableBytes, Block.WritableAt, Block.isWritable, Mem.setBytes, litBlk] at hw

/-- `(int){i++} + i`: the initialiser's write of `i` (block 1) is in the
literal's footprint, unsequenced with the read of `i` in the other
operand (the initialiser is not a full expression, 6.8p4), so undefined
(6.5p2). -/
theorem lit_init_conflict_ub (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) (m : Mem) :
    Step LS E log (.expr (.op plusNode intTy [.op (litN ⟨[]⟩) intTy [.val .void [⟨true, 1, 0, 4, false, false, false, .plain⟩]],
        .val (.int 0) [⟨false, 1, 0, 4, false, false, false, .plain⟩]]) c k (actOf intTy) stk m) none .wrong :=
  .exprConflictUB ⟨_, _, _, .val .void [], .val .void [], .here, 0, 1, _, _, by decide, rfl, rfl,
    by simp [Conflict, RExpr.touched, touchedList, Touch.Same]⟩

/-- `(int[2]){i++, i++}`: the initialisers are indeterminately sequenced
(6.7.9p23), not unsequenced: the second increment, evaluated after the
first is held and written (their footprints settled), conflicts with
nothing, and its value is then held for the second write. -/
theorem lit_inits_no_conflict (e : Ast.Expr) :
    ¬ ExprConflict (.op (litN ⟨[stB e]⟩) int2Ty [.seqd (litN ⟨[stB e]⟩) int2Ty
        [⟨true, 1, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, true, false, false, .plain⟩]
        (.val (.int 1) [⟨true, 1, 0, 4, false, false, false, .plain⟩]), op1 int2Ty]) ∧
      Red (XL int2Ty) (.seqd (litN ⟨[stB e]⟩) int2Ty
          [⟨true, 1, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, true, false, false, .plain⟩]
          (.val (.int 1) [⟨true, 1, 0, 4, false, false, false, .plain⟩])) (litMem int2Ty 8)
        (.op (litN ⟨[stB e]⟩) int2Ty [.val (.int 1)
          [⟨true, 1, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, true, false, false, .plain⟩, ⟨true, 1, 0, 4, false, false, false, .plain⟩]])
        (litMem int2Ty 8) := by
  refine ⟨?_, .litEval⟩
  rintro ⟨n, ty, kids, r', e', hp, i, j, ki, kj, hne, hi, hj, hc⟩
  replace hi := unseqKids_getElem? hi; replace hj := unseqKids_getElem? hj
  cases hp with
  | here =>
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at hi hj <;> subst hi hj <;>
      simp_all [litOpen, Conflict, RExpr.touched, touchedList]
  | kid hk hp =>
    rename_i i' _ _
    rcases i' with _ | _ | i' <;> simp at hk
    · subst hk
      cases hp with
      | seqd hp => cases hp
    · subst hk
      cases hp with
      | here => simp at hi
      | kid hk' _ => simp at hk'

/-- A held value that cannot be stored (the `.void` of a call to a
function that reached its `}`) has no write: undefined
(`RedUB.litStoreUB`), as for a declared object. -/
theorem lit_void_store_ub :
    RedUB (XL intTy) (.op (litN #[st7]) intTy [.val .void [], .val .void []]) (litMem intTy 4) ∧
      ¬ ∃ r' m', Red (XL intTy) (.op (litN #[st7]) intTy [.val .void [], .val .void []]) (litMem intTy 4) r' m' := by
  have e : (XL intTy).act.localVar litName = some (lvOf intTy) := rfl
  refine ⟨.litStoreUB (c := .int 4 true) (al := 4) rfl rfl rfl rfl rfl rfl
    (fun ⟨_, hi⟩ => by cases hi with | mk _ _ he => cases he) slots_nil, ?_⟩
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift hl => simp [liftThrough, litN] at hl
  | @litPick x steps hs ty fp m lv path e off sty i _ _ hsl => rcases i with _ | _ | i <;> simp [litOpen] at hsl
  | @litPickBF x steps hs ty fp m lv path e off bf i _ _ hsl => rcases i with _ | _ | i <;> simp [litOpen] at hsl
  | litStore _ hl hst hs ha _ hi =>
    rw [e] at hl; cases hl
    simp [st7] at hst; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hst
    simp [subobject, lvOf] at hs; obtain ⟨rfl, rfl⟩ := hs
    have ea : accessOf (XL intTy).L.target intTy = some (.int 4 true, 4) := rfl
    rw [ea] at ha; cases ha
    cases hi with
    | mk _ _ he => cases he
  | litZero _ _ hs => simp [st7] at hs
  | litZeroAgg _ _ hs => simp [st7] at hs
  | litString _ _ hs => simp [st7] at hs
  | litBFIndet _ _ _ _ hi => simp [bfIndetVal] at hi
  | litZeroBF _ _ hs => simp [st7] at hs
  | vmStride hk => simp [vmStride, litN] at hk

/-- A literal with a volatile part is outside the domain: its store is
never picked (no step), and the node is not in the slice, so it is stuck,
not undefined. -/
theorem lit_volatile_stuck :
    ¬ RedInSlice T (.op (litN #[st7]) volIntTy [.val .void [], op1 volIntTy]) ∧
      ¬ ∃ r' m', Red (XL volIntTy) (.op (litN #[st7]) volIntTy [.val .void [], op1 volIntTy])
        (litMem volIntTy 4 (vol := [(0, 4)])) r' m' := by
  refine ⟨by simp [RedInSlice, NodeInSlice, litN], ?_⟩
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift hl => simp [liftThrough, litN] at hl
  | @litPick x steps hs ty fp m lv path e off sty i hl hst _ _ hsub hv =>
    have e : (XL volIntTy).act.localVar litName = some (lvOf volIntTy) := rfl
    rw [e] at hl; cases hl
    rcases i with _ | i <;> simp [st7] at hst
    obtain ⟨rfl, rfl⟩ := hst
    simp [subobject, lvOf] at hsub
    obtain ⟨h1, h2⟩ := hsub
    subst h1 h2
    simp [hasVolatile, volIntTy] at hv
  | litZero _ _ hs => simp [st7] at hs
  | litZeroAgg _ _ hs => simp [st7] at hs
  | litString _ _ hs => simp [st7] at hs
  | @litPickBF x steps hs ty fp m lv path e off bf i hl hst _ hbf =>
    have el : (XL volIntTy).act.localVar litName = some _ := rfl
    rw [el] at hl; cases hl
    rcases i with _ | i <;> simp [st7] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact bfNone hbf rfl
  | litZeroBF _ _ hs => simp [st7] at hs

/-! ### Statement expressions -/

def three : Ast.Expr := ex (.intConst 3)

/-- `({ s; 3; })` with no objects. -/
def seN (body : Array Stmt) (v : Option Ast.Expr) : ExprNode := .stmtExpr #[] body v
def seSrc (body : Array Stmt) (v : Option Ast.Expr) : RExpr := .src (.mk (seN body v) intTy .rvalue default)

/-- An operand not yet evaluated and a value that has made no access do
not conflict. -/
theorem noConflict_src (n : ExprNode) (ty : QualType) (a : Ast.Expr) (v : Val) :
    ¬ ExprConflict (.op n ty [.src a, .val v []]) := by
  rintro ⟨n', ty', kids, r', e', hp, i, j, ki, kj, hne, hi, hj, hc⟩
  replace hi := unseqKids_getElem? hi; replace hj := unseqKids_getElem? hj
  cases hp with
  | here =>
    obtain ⟨x, hx, -⟩ := hc
    rcases i with _ | _ | i <;> simp at hi <;> subst hi <;> simp [RExpr.touched] at hx
  | @kid _ _ _ i' _ _ _ _ hk hp =>
    rcases i' with _ | _ | i' <;> simp at hk <;> subst hk <;> cases hp

/-- **Entry**: a statement expression at an evaluable position runs its
statements in the activation (here with no objects), and the enclosing
expression waits with a hole for its value, as for a call (GCC: the
evaluation is not interleaved with the rest of the expression). -/
theorem stmt_expr_enters (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame)
    (m : Mem) :
    Step LS E log (.expr (.op plusNode intTy [seSrc #[sx] (some three), .val (.int 1) []]) c k a stk m) none
      (.stmt .null (.seq [sx]
        (.stmtExpr [] (some three) [sx] (.op plusNode intTy [.hole [], .val (.int 1) []]) c k)) a stk m) :=
  .stmtExprS (noConflict_src _ _ _ _) (.kid (i := 0) rfl .here) .nil rfl

/-- **Not entered with a read-modify-write in progress** (C17
6.5.2.4p2, 6.5.16.2p3, as for a call): `({ s; 3; }) + x++` with `x++`'s
store pending (`PendStore.rmw`) has `RExpr.rmwOpen`, so
`Step.stmtExprS` does not apply; the store is made first. -/
theorem stmt_expr_rmw_blocked (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (a : Act)
    (stk : List Frame) (m : Mem) (st : PendStore) (hst : st.rmw = true) (ev : Option Event) (s : State)
    (h : Step LS E log
      (.expr (.op plusNode intTy [seSrc #[sx] (some three), .pend st (.val (.int 1) [])]) c k a stk m) ev s) :
    ∀ body bs v b e' c' k' a' m', s ≠ .stmt .null (.seq body (.stmtExpr bs v b e' c' k')) a' stk m' := by
  intro body bs v b e' c' k' a' m' he
  subst he
  cases h with
  | stmtExprS _ _ _ hr | call _ _ hr => simp [RExpr.rmwOpen, rmwOpenList, heldRead, hst] at hr

/-- The memory after the statement expression's `int` object is placed. -/
def mI (m : Mem) : Mem := (m.alloc 4 4 (LS.declTy (actOf intTy).unit iLv.type) [] (.object true) .unit false).1

/-- **Entry with an object**: `({ int i = ...; ...; }) + 1`, here with
the object `i`. Entering allocates a new block for `i` (`AllocLocals`,
where it can be placed), binds `i` to it in the activation the body runs
in, and records the block in the continuation. When the value (here `2`,
as for `({ int i = 1; i + 1; })`) fills the hole, that block ends
(`Step.stmtExprVal`), so it is no longer alive. The body's own steps are
the ordinary statement and expression rules. -/
theorem stmt_expr_local (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame)
    (m : Mem) (body : Array Stmt) (hc : ∃ pl, (mI m).Consistent pl) :
    let e := Ast.Expr.mk (.stmtExpr #["i"] body (some three)) intTy .rvalue default
    let a' := (actOf intTy).bind "i" m.next
    let k' := Cont.stmtExpr [m.next] (some three) body.toList (.op plusNode intTy [.hole [], .val (.int 1) []]) c k
    Step LS E log (.expr (.op plusNode intTy [.src e, .val (.int 1) []]) c k (actOf intTy) stk m) none
        (.stmt .null (.seq body.toList k') a' stk (mI m)) ∧
      a'.locals "i" = some m.next ∧
      ∀ fp m', Step LS E log (.expr (.val (.int 2) fp) .stmtVal k' a' stk m') none
        (.expr (.op plusNode intTy [.val (.int 2) [], .val (.int 1) []]) c k a' stk (m'.freeAll [m.next])) ∧
        ∀ blk, (m'.freeAll [m.next]).blocks m.next = some blk → blk.alive = false := by
  intro e a' k'
  refine ⟨.stmtExprS (noConflict_src _ _ _ _) (.kid (i := 0) rfl .here) (.cons (lv := iLv) rfl rfl hc .nil) rfl,
    by simp [a', Act.bind], fun fp m' => ⟨.stmtExprVal (.kid (i := 0) rfl .here), ?_⟩⟩
  intro blk hb
  cases h : m'.blocks m.next with
  | none => simp [Mem.freeAll, Mem.free, Mem.update, h] at hb
  | some b0 => simp [Mem.freeAll, Mem.free, Mem.update, h] at hb; rw [← hb]

/-- **The value**: after the statements, the value is evaluated, a full
expression of its own, while the objects (block 5) are alive; then they
end and the value fills the hole, without its footprint (the read of `i`
in block 1). -/
theorem stmt_expr_value (E : EnvSpec) (log : List Event) (body : List Stmt) (c : ExprCont) (k : Cont) (a : Act)
    (stk : List Frame) (m : Mem) :
    Step LS E log (.stmt .null
        (.stmtExpr [5] (some three) body (.op plusNode intTy [.hole [], .val (.int 1) []]) c k) a stk m) none
      (.expr (.src three) .stmtVal
        (.stmtExpr [5] (some three) body (.op plusNode intTy [.hole [], .val (.int 1) []]) c k) a stk m) ∧
    Step LS E log (.expr (.val (.int 3) [⟨false, 1, 0, 4, false, false, false, .plain⟩]) .stmtVal
        (.stmtExpr [5] (some three) body (.op plusNode intTy [.hole [], .val (.int 1) []]) c k) a stk m) none
      (.expr (.op plusNode intTy [.val (.int 3) [], .val (.int 1) []]) c k a stk (m.freeAll [5])) :=
  ⟨.stmtExprEnd, .stmtExprVal (.kid (i := 0) rfl .here)⟩

/-- `i++ + ({ +i; })`: the statement expression's read of `i` is not
interleaved with the increment (GCC), and is in no footprint of the
enclosing expression, so the addition is defined; `i++ + i` is not. -/
theorem stmt_expr_no_leak (E : EnvSpec) (log : List Event) (body : List Stmt) (c : ExprCont) (k : Cont) (a : Act)
    (stk : List Frame) (m : Mem) :
    Step LS E log (.expr (.val (.int 0) [⟨false, 1, 0, 4, false, false, false, .plain⟩]) .stmtVal
        (.stmtExpr [] none body (.op plusNode intTy [.val (.int 0) [⟨true, 1, 0, 4, false, false, false, .plain⟩], .hole []]) c k) a stk m)
      none (.expr (.op plusNode intTy [.val (.int 0) [⟨true, 1, 0, 4, false, false, false, .plain⟩], .val (.int 0) []]) c k a stk m) ∧
    ¬ KidsConflict [.val (.int 0) [⟨true, 1, 0, 4, false, false, false, .plain⟩], .val (.int 0) []] ∧
    KidsConflict [.val (.int 0) [⟨true, 1, 0, 4, false, false, false, .plain⟩], .val (.int 0) [⟨false, 1, 0, 4, false, false, false, .plain⟩]] := by
  refine ⟨.stmtExprVal (.kid (i := 1) rfl .here), ?_,
    ⟨0, 1, _, _, by decide, rfl, rfl, by simp [Conflict, RExpr.touched, Touch.Same]⟩⟩
  rintro ⟨i, j, ki, kj, hne, hi, hj, x, hx, y, hy, -⟩
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at hi hj hne <;> subst hi hj <;>
    simp [RExpr.touched] at hx hy

/-- The value expressions `i` and `v` of `({ i; })` and `({ v; })`, `v`
a `volatile int`. -/
def iLval : Ast.Expr := .mk (.var (.local "i")) intTy .lvalue default
def vLval : Ast.Expr := .mk (.var (.local "v")) volIntTy .lvalue default

/-- An lvalue result designates its object (`({ i; }) = 3`). -/
theorem stmt_expr_lvalue (E : EnvSpec) (log : List Event) (n : ExprNode) (c : ExprCont) (k : Cont) (a : Act)
    (stk : List Frame) (m : Mem) :
    Step LS E log (.expr (.loc (.blk 1 0) []) .stmtVal
        (.stmtExpr [5] (some iLval) [] (.op n intTy [.hole [], .val (.int 3) []]) c k) a stk m) none (.expr (.op n intTy [.loc (.blk 1 0) [], .val (.int 3) []]) c k a stk (m.freeAll [5])) :=
  .stmtExprLoc (.kid (i := 0) rfl .here) (fun b hb off h => by simp at hb; subst hb; cases h)
    (fun _ _ _ _ => ⟨nofun, nofun⟩) (fun _ h => by cases h; decide)

/-- A volatile lvalue result, `({ v; }) = 3` with `v` a `volatile int`,
is stuck: the frontend keeps it an lvalue, GCC rejects it, so it is
outside the domain (not an access through a volatile lvalue). -/
theorem stmt_expr_volatile_lvalue_stuck (E : EnvSpec) (log : List Event) (n : ExprNode) (c : ExprCont)
    (k : Cont) (a : Act) (stk : List Frame) (m : Mem) (ev : Option Event) (s' : State) :
    ¬ Step LS E log (.expr (.loc (.blk 1 0) []) .stmtVal
        (.stmtExpr [5] (some vLval) [] (.op n intTy [.hole [], .val (.int 3) []]) c k) a stk m) ev s' := by
  intro h
  cases h
  case exprStep _ hp hr => obtain ⟨_, hp⟩ := hp.plug; cases hp; cases hr
  case exprConflictUB hx => obtain ⟨_, _, _, _, _, hp, -⟩ := hx; cases hp
  all_goals (try cases ‹CallStep _ _ _ _ _ _ _ _ _ _ _›) <;> (try cases ‹Plug _ _ _ _›) <;> (try cases ‹PlugRet _ _ _ _›) <;>
    (try simp_all [RedInSlice, VolRedex, Mem.norm]) <;> (try cases ‹Red _ _ _ _ _›) <;> (try cases ‹RedUB _ _ _›) <;>
    (try cases ‹BFRedex _ _›) <;> (try cases ‹VolStep _ _ _ _ _ _›) <;> (try cases ‹Plug2 _ _ _ _ _ _›) <;> (try cases ‹VolRMW _ _ _ _ _ _ _›) <;>
    (try simp [RedInSlice, VolRMWRedex, NullptrRedex, accessed, bfAccessed, vaAccessed] at *) <;>
    (try cases ‹PlugRet _ _ _ _›) <;> (try cases ‹AtomicStep _ _ _ _ _ _›) <;>
    (try cases ‹AtomicVolStep _ _ _ _ _ _ _›) <;> (try simp [AtomicRedex] at *) <;> (try cases ‹AtomicUBSome _ _ _›)
  all_goals simp_all [vLval, volIntTy, Expr.ty, QualType.quals]

/-- An lvalue result whose pointer is still ambiguous between the end
of the statement expression's block 5 and the start of block 6 (`.amb 5
6 0`), once an earlier access has resolved it to block 6
(`ambChoice 0 = some true`, so `Mem.norm` gives `.blk 6 0`), designates
block 6, which outlives the statement expression: the result is used. -/
theorem stmt_expr_lvalue_resolved (E : EnvSpec) (log : List Event) (n : ExprNode) (c : ExprCont) (k : Cont)
    (a : Act) (stk : List Frame) (m : Mem) :
    Step LS E log (.expr (.loc (.amb 5 6 0) []) .stmtVal
        (.stmtExpr [5] none [] (.op n intTy [.hole []]) c k) a stk { m with ambChoice := fun _ => some true }) none
      (.expr (.op n intTy [.loc (.amb 5 6 0) []]) c k a stk ({ m with ambChoice := fun _ => some true }.freeAll [5])) :=
  .stmtExprLoc (.kid (i := 0) rfl .here) (fun b hb off h => by obtain rfl := List.mem_singleton.1 hb; simp [Mem.norm, Mem.choiceOf] at h)
    (fun _ _ _ _ => ⟨by simp [Mem.norm, Mem.choiceOf], by simp [Mem.norm, Mem.choiceOf]⟩) (fun _ h => by cases h)

/-- `({ (int){42}; })`: the lvalue result designates the statement
expression's own object (its literal, block 5), which ends with it, so
the result is never used: stuck, not a read of a dead object. -/
theorem stmt_expr_own_lvalue_stuck (E : EnvSpec) (log : List Event) (n : ExprNode) (c : ExprCont) (k : Cont)
    (a : Act) (stk : List Frame) (m : Mem) (ev : Option Event) (s' : State) :
    ¬ Step LS E log (.expr (.loc (.blk 5 0) []) .stmtVal
        (.stmtExpr [5] none [] (.op n intTy [.hole []]) c k) a stk m) ev s' := by
  intro h
  cases h
  case exprStep _ hp hr => obtain ⟨_, hp⟩ := hp.plug; cases hp; cases hr
  case exprConflictUB hx => obtain ⟨_, _, _, _, _, hp, -⟩ := hx; cases hp
  all_goals (try cases ‹CallStep _ _ _ _ _ _ _ _ _ _ _›) <;> (try cases ‹Plug _ _ _ _›) <;> (try cases ‹PlugRet _ _ _ _›) <;>
    (try simp_all [RedInSlice, VolRedex, Mem.norm]) <;> (try cases ‹Red _ _ _ _ _›) <;> (try cases ‹RedUB _ _ _›) <;>
    (try cases ‹BFRedex _ _›) <;> (try cases ‹VolStep _ _ _ _ _ _›) <;> (try cases ‹Plug2 _ _ _ _ _ _›) <;> (try cases ‹VolRMW _ _ _ _ _ _ _›) <;>
    (try simp [RedInSlice, VolRMWRedex, NullptrRedex, accessed, bfAccessed, vaAccessed] at *) <;>
    (try cases ‹PlugRet _ _ _ _›) <;> (try cases ‹AtomicStep _ _ _ _ _ _›) <;>
    (try cases ‹AtomicVolStep _ _ _ _ _ _ _›) <;> (try simp [AtomicRedex] at *) <;> (try cases ‹AtomicUBSome _ _ _›)

/-- A statement expression with no value (the frontend's VLA bound,
`(({ __vla_bound.0 = n; }), rest)`): after its statements it is `void`,
which the comma discards, and the comma goes on with `rest`. -/
theorem stmt_expr_void_comma (E : EnvSpec) (log : List Event) (body : List Stmt) (a b : Ast.Expr) (c : ExprCont)
    (k : Cont) (act : Act) (stk : List Frame) (m : Mem) :
    Step LS E log (.stmt .null (.stmtExpr [] none body (.op (.comma a b) intTy [.hole []]) c k) act stk m) none
      (.expr (.op (.comma a b) intTy [.val .void []]) c k act stk (m.freeAll [])) ∧
    Step LS E log (.expr (.op (.comma a b) intTy [.val .void []]) c k act stk (m.freeAll [])) none
      (.expr (.seqd (.comma a b) intTy [] (.src b)) c k act stk (m.freeAll [])) := by
  refine ⟨.stmtExprVoid (.kid (i := 0) rfl .here), .exprStep ?_ (.of_plug (by rfl) .here) (.commaL (fp := []) rfl)⟩
  rintro ⟨n', ty', kids, r', e', hp, i, j, ki, kj, hne, hi, hj, -⟩
  replace hi := unseqKids_getElem? hi; replace hj := unseqKids_getElem? hj
  cases hp with
  | here => rcases i with _ | i <;> rcases j with _ | j <;> simp_all
  | kid hk hp => rename_i i' _ _; rcases i' with _ | i' <;> simp at hk; subst hk; cases hp

/-- `while (x) while (({ if (y) break; 1; })) s;`: a `break` in the
statement expression of the inner loop's condition leaves its objects
(block 5) and the outer loop (GCC: in a loop's condition, `break` and
`continue` are the enclosing loop's); `continue` goes on with the outer
loop. -/
theorem stmt_expr_break_outer (e : RExpr) (cc : Ast.Expr) (s : Stmt) (k : Cont) :
    (Cont.stmtExpr [5] none [] e (.whileCond cc s) (.loopWhile cn sx k)).breakOut = some ([5], k) := rfl

theorem stmt_expr_continue_outer (e : RExpr) (cc : Ast.Expr) (s : Stmt) (k : Cont) :
    (Cont.stmtExpr [5] none [] e (.whileCond cc s) (.loopWhile cn sx k)).continueAt =
      some ([5], .loopWhile cn sx k) := rfl

/-- A `return` in a statement expression ends its objects with the
function's (`Cont.scopes`). -/
theorem stmt_expr_return_frees (e : RExpr) (c : ExprCont) :
    (Cont.stmtExpr [5] none [] e c kOuter).scopes = [5, 0] := rfl

/-- `({ L: s; if (c) goto L; 3; })`: the `goto` finds `L` in the
statement expression's statements (`Cont.seekIn`) and continues there,
with the rest of them, leaving and entering no block. -/
def seBody : List Stmt := [.label "L" sx, .ite cn (.goto "L") .null]

theorem stmt_expr_goto_inside (E : EnvSpec) (log : List Event) (e : RExpr) (c : ExprCont) (stk : List Frame)
    (m : Mem) :
    Step LS E log (.stmt (.goto "L") (.seq [] (.stmtExpr [] (some three) seBody e c kOuter)) actF stk m) none
      (.stmt (.label "L" sx) (.seq [.ite cn (.goto "L") .null] (.stmtExpr [] (some three) seBody e c kOuter))
        actF stk m) :=
  .gotoInS rfl rfl (fun b hb => by simpa [Cont.scopes] using hb) .nil

/-- `({ { int y; L: s; } goto L; 3; })`: the `goto` to the label in a
nested block of the statement expression enters that block, where `y`
can be placed: `y` gets a new block (`m.next`, bound in the activation),
the block's end is in the continuation, and after it the rest of the
statement expression's statements and the statement expression itself,
which still gives the value `3`. -/
def yBody : List Stmt := [.block #["y"] #[.label "L" sx], .goto "L"]

theorem stmt_expr_goto_into_block (E : EnvSpec) (log : List Event) (e : RExpr) (c : ExprCont) (stk : List Frame)
    (m : Mem) (hc : ∃ pl, (SemTestsJump.mY m LS).Consistent pl) :
    Step LS E log (.stmt (.goto "L") (.seq [] (.stmtExpr [] (some three) yBody e c kOuter)) actF stk m) none
      (.stmt (.label "L" sx) (.seq [] (.endBlock [m.next] (.seq [.goto "L"]
        (.stmtExpr [] (some three) yBody e c kOuter)))) (actF.bind "y" m.next) stk (SemTestsJump.mY m LS)) :=
  .gotoInS rfl rfl (fun b hb => by simpa [Cont.scopes] using hb)
    (.block (.cons (lv := SemTestsJump.lvy) rfl rfl hc .nil) (.seq .nil))

/-- `({ L: s; if (c) goto L; ({ if (c) goto L; 1; }); })`, the jump
made from a statement expression inside the value: the label is in the
enclosing statement expression's statements, whose value is still there
when they run again (`Step.stmtExprEnd` keeps it). -/
theorem stmt_expr_goto_back_from_value (E : EnvSpec) (log : List Event) (e e₂ : RExpr) (c : ExprCont)
    (stk : List Frame) (m : Mem) :
    Step LS E log (.stmt (.goto "L") (.seq [] (.stmtExpr [] (some cn) [.ite cn (.goto "L") .null] e₂ .stmtVal
        (.stmtExpr [] (some three) seBody e c kOuter))) actF stk m) none
      (.stmt (.label "L" sx) (.seq [.ite cn (.goto "L") .null] (.stmtExpr [] (some three) seBody e c kOuter))
        actF stk m) :=
  .gotoInS rfl rfl (fun b hb => by simpa [Cont.scopes] using hb) .nil

/-- The same `goto` from inside a block in the statement expression
(block 7) first leaves that block. -/
theorem stmt_expr_goto_inside_leave (E : EnvSpec) (log : List Event) (e : RExpr) (c : ExprCont) (stk : List Frame)
    (m : Mem) :
    Step LS E log (.stmt (.goto "L") (.seq [] (.endBlock [7] (.seq [] (.stmtExpr [] (some three) seBody e c kOuter))))
        actF stk m) none
      (.stmt (.goto "L") (.seq [.ite cn (.goto "L") .null] (.stmtExpr [] (some three) seBody e c kOuter)) actF stk
        (m.freeAll [7])) :=
  .gotoInLeave rfl rfl ⟨7, by simp [Cont.scopes], by simp [Cont.scopes, kOuter]⟩

/-- A `goto B` from inside a statement expression (its objects in block
5) to a label of the function body leaves the statement expression,
ending its objects, and abandons the enclosing expression. -/
theorem stmt_expr_goto_out (E : EnvSpec) (log : List Event) (e : RExpr) (c : ExprCont) (stk : List Frame) (m : Mem) :
    Step LS E log (.stmt (.goto "B") (.seq [] (.stmtExpr [5] none [] e c kOuter)) actF stk m) none
      (.stmt (.goto "B") (.seq [inner, .goto "L"] (.endBlock [0] (.endBlock [] .stop))) actF stk (m.freeAll [5])) :=
  .gotoLeave rfl rfl ⟨5, by simp [Cont.scopes], by simp [Cont.scopes]⟩

/-- An object too large to be placed (`char[1UL << 47]`; see
`Block.Fits`). -/
def bigLv : LocalVar :=
  { name := "big", type := .mk (.array (.mk (.int .char) {} none) (.fixed (2 ^ 47))) {} none, align := 1,
    loc := default }

def actBig : Act :=
  { unit := 0, fn := default, body := { params := #[], locals := #[bigLv], body := .null }, locals := fun _ => none,
    va := none }

/-- An object of `2 ^ 47` bytes cannot be placed (the allocation cause
of `block_alloc_ub`, `stmt_expr_alloc_ub` and
`stmt_expr_goto_inside_ub`; see `Block.Fits`). -/
theorem big_unplaceable (m : Mem) (al : Nat) {ty : DeclTy} (vr : List (Nat × Nat)) (k : BlockKind) :
    ¬ ∃ pl, Mem.Consistent (m.alloc (2 ^ 47) al ty vr k .unit false).1 pl := by
  rintro ⟨pl, hc⟩
  obtain ⟨-, -, ⟨hal, hle, -⟩, -⟩ := hc.1 m.next _ (by simp [Mem.alloc, Mem.update] <;> rfl)
  simp only [Mem.addrBound] at hal hle
  omega

/-- `big` cannot be placed (see `big_unplaceable`). -/
theorem big_no_alloc (m : Mem) : ¬ ∃ a' m' bs, AllocLocals LS actBig m ["big"] a' m' bs := by
  rintro ⟨a', m', bs, h⟩
  cases h with
  | cons hl hn hp _ =>
    have e : actBig.localVar "big" = some bigLv := rfl
    rw [e] at hl; cases hl
    have e' : objSize LS.target (LS.comps actBig.unit) bigLv.type.ty = some (2 ^ 47) := rfl
    rw [e'] at hn; cases hn
    exact big_unplaceable _ _ _ _ hp

/-- See `Step.stmtExprUB`. -/
theorem stmt_expr_alloc_ub (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) (m : Mem) :
    Step LS E log (.expr (.op plusNode intTy [.src (.mk (.stmtExpr #["big"] #[] none) intTy .rvalue default),
        .val (.int 1) []]) c k actBig stk m) none .wrong :=
  .stmtExprUB (noConflict_src _ _ _ _) (.kid (i := 0) rfl .here)
    (fun x hx => ⟨bigLv, by simp at hx; subst hx; rfl, rfl⟩) (big_no_alloc m) rfl

/-- `{ char big[1UL << 47]; }` (see `Step.blockUB`). -/
theorem block_alloc_ub (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) (m : Mem) :
    Step LS E log (.stmt (.block #["big"] #[]) k actBig stk m) none .wrong :=
  .blockUB (fun x hx => ⟨bigLv, by simp at hx; subst hx; rfl, rfl⟩) (big_no_alloc m)

/-- `({ { char big[1UL << 47]; L: s; } goto L; })` (see
`Step.gotoInUB`). -/
def bigBody : List Stmt := [.block #["big"] #[.label "L" sx], .goto "L"]

theorem stmt_expr_goto_inside_ub (E : EnvSpec) (log : List Event) (e : RExpr) (c : ExprCont) (stk : List Frame)
    (m : Mem) :
    Step LS E log (.stmt (.goto "L") (.seq [] (.stmtExpr [] none bigBody e c .stop)) actBig stk m) none .wrong := by
  refine .gotoInUB rfl rfl (fun b hb => by simp [Cont.scopes] at hb) ?_ ?_
  · intro xs hxs x hx
    simp at hxs; subst hxs; simp at hx; subst hx
    exact ⟨bigLv, rfl, rfl⟩
  · rintro ⟨a', m', k', h⟩
    cases h with
    | block hal _ => exact big_no_alloc m ⟨_, _, _, hal⟩

end VerifiedCC.C.SemTestsCompLit
