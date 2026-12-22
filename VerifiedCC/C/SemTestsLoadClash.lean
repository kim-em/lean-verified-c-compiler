/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsSmallGaps
import VerifiedCC.C.SemTestsVolatileFrontend
import VerifiedCC.C.SemTestsSmallGapsFrontend
import VerifiedCC.C.SemTestsBitfields

/-!
# A load against a pending write in its designator (C17 6.5p2)

In `a[a[0]++]` with `a[0]` zero, the lvalue conversion reads `a[0]`,
whose increment, in the designator, is not sequenced before that read
(6.5p1 orders only the operands' value computations before the
operator's; 6.5.2.4p2), so the behaviour is undefined (6.5p2). The
load rules (`Red.load`, `Red.loadNullptr`, `VolStep.load`) ask that the
read not clash with an unsettled write in the designator's footprint
(`WriteClash`); one that does has no step, and is undefined
(`Step.exprUB`, `RedUB.nullptrAccess`, `Step.volUB`). The tests:

* the shapes the frontend gives: the increment of `a[a[0]++]` is inside
  the designator of the outer lvalue conversion, and the one of
  `(a[0]++, a[a[0]])` is not (`frontend_load_designator`);
* each UB case: `a[a[0]++]` (`load_clash_ub`), a character read of a
  byte of `x` while `x`'s increment is pending (`load_byte_clash_ub`),
  a `nullptr_t` element (`nullptr_load_clash_ub`), a volatile element
  (`vol_load_clash_ub`);
* the defined ones: `a[a[0]++]` reading another element
  (`load_other_elem_ok`), `a[i++]` (`load_other_object_ok`), a settled
  increment as in `a[(a[0]++, 0)]` (`load_settled_ok`), the load of
  `(a[0]++, a[a[0]])` after the comma (`load_after_comma_ok`), and the
  `nullptr_t` and volatile loads with a settled footprint
  (`nullptr_load_settled_ok`, `vol_load_settled_ok`).

Two step-level traces start from the increment, `a[0]++` with `a[0]`
zero and `a` decayed: in `a[a[0]++]` the increment's footprint reaches
the load, which is undefined (`load_clash_steps`, `Step.exprUB`); in
`a[(a[0]++, 0)]` the comma settles it and the load reads 1
(`load_comma_steps`).
A bit-field load asks the same of each touch of the field's footprint
(`Red.bfLoad`, `BFClash`): `BFClash` with the store's footprint is the
same check as with the load's (`bfClash_read`), and
`SemTestsBitfields.bf_load_clash` has `s[s[0].a++].a` undefined and
`s[(s[0].a++, 0)].a` defined.
-/

namespace VerifiedCC.C.SemTestsLoadClash

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1

/-! ### Fixtures -/

/-- An element of `int a[2]` (its node does not matter to the rules). -/
def aE : Ast.Expr := .mk (.var (.local "a")) intTy .lvalue default

/-- `unsigned char`. -/
def ucharTy : QualType := .mk (.int .uchar) {} none

/-- The lvalue conversion of the `int` object at `p`, whose designator's
evaluation made the accesses `fp`. -/
def loadAt (p : Ptr) (fp : Footprint) : RExpr := .op (.conv .lvalue aE false false []) intTy [.loc p fp]

/-- The footprint of `a[0]++` (block 0, offset 0): its read and its
pending update. -/
def incA0 : Footprint := [⟨false, 0, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, false, false, false, .plain⟩]

/-- `a[0]` holding 2 (after `a[0]++` from 1 stored) and `a[1]` 0. -/
def a21 : Mem := mem1 { blk0 (fxInts 2) 8 4 (.object true) .unit none false with
  contents := fun i => if i = 0 then .int 2 else .int 0 }

theorem exposeInts (m : Mem) : ∀ l : List (BitVec 8), Mem.ExposeFrags m (l.map .int) m
  | [] => .nil
  | _ :: l => .other (fun _ _ h => by cases h) (exposeInts m l)

/-- An `int` access at offset `off` of a one-block memory resolves. -/
theorem resolveAt (blk : Block) (off : Nat) (hb : (mem1 blk).blocks 0 = some blk) (hl : blk.alive = true)
    (ho' : blk.isObject = true) (hs : off + 4 ≤ blk.size) (hal : 4 ∣ blk.align) (ho : 4 ∣ off) :
    (mem1 blk).Resolve (.blk 0 off .whole) 4 4 0 off :=
  .blk hb hl .whole ho' hs (aligned_of _ _ _ off 4 hb hal ho)

/-- The lvalue conversion of `volatile int` at offset 4 of block 0. -/
def vLoad (fp : Footprint) : RExpr :=
  .op (.conv .lvalue (SemTestsVolatile.lv SemTestsVolatile.vintTy) false false []) SemTestsVolatile.intTy
    [.loc (.blk 0 4 .whole) fp]

/-- `SemTestsVolatile`'s 8-byte block, a `volatile int[2]`, holding 7 at offset 4. -/
def v7 : Mem := SemTestsVolatile.mem 8 SemTestsVolatile.seven SemTestsVolatile.vI2

/-! ### The frontend's shapes -/

section Frontend
open Lean Elab Tactic VerifiedCC.C.SemTestsVolatileFrontend VerifiedCC.C.SemTestsSmallGapsFrontend

/-- The number of `++`/`--` nodes in `e`. -/
partial def incs (e : Ast.Expr) : Nat :=
  (match e.node with | .incDec .. | .ptrIncDec .. => 1 | _ => 0) +
    ((SemTestsVolatileFrontend.operands e.node).map incs).sum

/-- For an lvalue conversion: the `++`/`--` nodes in its designator, the
evaluation whose accesses are in the footprint `Red.load` checks. -/
def desigIncs (e : Ast.Expr) : Option Nat :=
  match e.node with
  | .conv .lvalue x _ _ _ => some (incs x)
  | _ => none

/-- The returned expression's shape: for an lvalue conversion, the
increments in its designator; for a comma, `1000 +` those of its second
operand's (the load after the sequence point). -/
def retShape (ss : List Stmt) : Option Nat :=
  ss.findSome? fun
    | .ret (some e) => match e.node with
      | .comma _ b => (desigIncs b).map (1000 + ·)
      | _ => desigIncs e
    | _ => none

/-- **The frontend gives `a[a[0]++]` an lvalue conversion whose
designator holds the increment** (so its pending write is in the
footprint `Red.load` checks), and so for `s[s[0].m++].m` and
`*(p + (*p)++)`; **in `(a[0]++, a[a[0]])` the load is after the comma**,
with no increment in its designator; `a[(a[0]++, 0)]` has the
increment in its designator, inside a comma (settled by `Red.commaL`). -/
theorem frontend_load_designator : True := by
  run_tac do
    SemTestsSmallGapsFrontend.expectOk ((stmtsOf "" "int a[2]; int f(void) { return a[a[0]++]; }").map retShape) (some 1)
    SemTestsSmallGapsFrontend.expectOk ((stmtsOf "" "struct S { int m; } s[2]; int f(void) { return s[s[0].m++].m; }").map retShape) (some 1)
    SemTestsSmallGapsFrontend.expectOk ((stmtsOf "" "int f(int *p) { return *(p + (*p)++); }").map retShape) (some 1)
    SemTestsSmallGapsFrontend.expectOk ((stmtsOf "" "int a[2]; int f(void) { return (a[0]++, a[a[0]]); }").map retShape) (some 1000)
    SemTestsSmallGapsFrontend.expectOk ((stmtsOf "" "int a[2]; int f(void) { return a[(a[0]++, 0)]; }").map retShape) (some 1)
  trivial

end Frontend

/-! ### Undefined -/

/-- **`a[a[0]++]` with `a[0]` zero is undefined** (C17 6.5p2): the load
of `a[0]` clashes with the pending increment in its designator, so the
redex of the slice has no step (`Step.exprUB`). -/
theorem load_clash_ub :
    RedInSlice T (loadAt (.blk 0 0 .whole) incA0) ∧ ¬ ∃ r' m', Red ctxA (loadAt (.blk 0 0 .whole) incA0) intObj r' m' :=
  ⟨⟨by simp [RExpr.done], rfl, rfl⟩, by
    rintro ⟨_, _, h₀⟩
    refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
    cases h with
    | defer => exact hnp _ _ rfl
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | load _ hacc hl hc =>
      cases hacc
      cases hl with
      | wide _ hl _ _ _ =>
        cases hl with
        | mk hr _ _ => cases hr with
          | blk => exact hc (by unfold WriteClash Touch.Same; decide)
      | other _ hl =>
      cases hl with
      | mk hr _ _ => cases hr with
        | blk => exact hc (by unfold WriteClash Touch.Same; decide)
    | loadNullptr _ ht => cases ht
    | loadAgg _ _ hc => exact nomatch hc⟩

/-- **A character read of a byte of `x` with `x`'s increment pending is
undefined** (`((unsigned char *)&x)[x++]` with `x` zero; `Touch.Same`:
a byte access to a byte of the scalar, which the cast's subscript may be:
`lvRepr`). -/
def xByteE : Ast.Expr :=
  let pc : QualType := .mk (.pointer ucharTy) {} none
  .mk (.deref (.mk (.ptrAdd (.mk (.conv .pointerToPointer
      (.mk (.addrOf (.mk (.var (.local "x")) intTy .lvalue default)) (.mk (.pointer intTy) {} none) .rvalue default)
      true false []) pc .rvalue default)
    (.mk (.intConst 0) intTy .rvalue default) 1 false) pc .rvalue default) true) ucharTy .lvalue default

theorem load_byte_clash_ub :
    ¬ ∃ r' m', Red ctxA (.op (.conv .lvalue xByteE false false []) intTy
      [.loc (.blk 0 0 .whole) incA0]) intObj r' m' := by
  rintro ⟨_, _, h₀⟩
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hacc hl hc =>
    cases hacc
    obtain ⟨_, _, hl⟩ := hl.toLoad
    cases hl with
    | mk hr _ _ => cases hr with
      | blk => exact hc (by unfold WriteClash Touch.Same; decide)
  | loadNullptr _ ht => cases ht
  | loadAgg _ _ hc => exact nomatch hc

/-- **A `nullptr_t` load clashing with a pending store is undefined**
(`n[(_Bool)(n[0] = nullptr)]`: the store to `n[0]` is pending, the index
is 0; `RedUB.nullptrAccess`). -/
theorem nullptr_load_clash_ub :
    RedUB ctxA (.op (.conv .lvalue SemTestsSmallGaps.npVar false false []) SemTestsSmallGaps.npTy
      [.loc (.blk 0 0 .whole) [⟨true, 0, 0, 8, false, false, false, .plain⟩]]) SemTestsSmallGaps.ptrObj := by
  refine .nullptrAccess ⟨rfl, rfl⟩ .refl ?_
  rintro ⟨_, _, h₀⟩
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | loadNullptr _ _ hl hc =>
    cases hl with
    | mk hr _ _ => cases hr with
      | blk => exact hc (by unfold WriteClash Touch.Same; decide)
  | load _ hacc => cases hacc
  | loadAgg _ _ hc => exact nomatch hc

/-- **A volatile load clashing with a pending write is undefined**
(`v[v[1]++ - 6]` with `v[1]` seven, for `volatile int v[2]`: the outer read
of `v[1]`, at offset 4, against the pending update of `v[1]` in the
footprint; `Step.volUB`). -/
theorem vol_load_clash_ub :
    VolRedex T (vLoad [⟨true, 0, 4, 4, false, false, false, .plain⟩]) ∧
      ¬ ∃ ev r' m', VolStep SemTestsVolatile.L (vLoad [⟨true, 0, 4, 4, false, false, false, .plain⟩]) v7 ev r' m' := by
  refine ⟨⟨rfl, rfl, id⟩, ?_⟩
  rintro ⟨ev, r', m', h⟩
  cases h with
  | load _ hacc hl hc =>
    cases hacc
    cases hl with
    | wide _ hl _ _ _ =>
      cases hl with
      | mk hr _ _ => cases hr with
        | blk => exact hc (by unfold WriteClash Touch.Same; decide)
    | other _ hl =>
    cases hl with
    | mk hr _ _ => cases hr with
      | blk => exact hc (by unfold WriteClash Touch.Same; decide)

/-! ### Traces from the increment -/

/-- `int *`. -/
def ptrQT : QualType := .mk (.pointer intTy) {} none

/-- `*(a + x)`, read: `a` decayed to the pointer to `a[0]` (block 0), and
the index `x`. -/
def wrapE (x : RExpr) : RExpr :=
  .op (.conv .lvalue aE false false []) intTy [.op (.deref (ex (.intConst 0)) false) intTy
    [.op (.ptrAdd (ex (.intConst 0)) (ex (.intConst 0)) 4 false) ptrQT [.val (.ptr (.blk 0 0 .whole)) [], x]]]

/-- The read of `*p`, its designator evaluated to `p`. -/
def derefE (p : Ptr) (fp : Footprint) : RExpr :=
  .op (.conv .lvalue aE false false []) intTy [.op (.deref (ex (.intConst 0)) false) intTy [.val (.ptr p) fp]]

/-- `a[0]++`, its operand designating `a[0]`. -/
def incE : RExpr := .op (.incDec false true aE (.signed 32) intTy false) intTy [.loc (.blk 0 0 .whole) []]

/-- The comma of `(a[0]++, 0)`. -/
def commaN : ExprNode := .comma (ex (.intConst 0)) (ex (.intConst 0))

theorem one {k ki kj : RExpr} {i j : Nat} (hij : i ≠ j) (hi : [k][i]? = some ki) (hj : [k][j]? = some kj) : False := by
  match i, j, hi, hj with
  | 0, 0, _, _ => exact hij rfl
  | _ + 1, _, hi, _ => simp at hi
  | _, _ + 1, _, hj => simp at hj

theorem get_single {k k' : RExpr} {i : Nat} (h : [k][i]? = some k') : k' = k := by
  match i, h with
  | 0, h => cases h; rfl
  | _ + 1, h => simp at h

theorem get_pair {a b k' : RExpr} {i : Nat} (h : [a, b][i]? = some k') : k' = a ∨ k' = b := by
  match i, h with
  | 0, h => cases h; exact .inl rfl
  | 1, h => cases h; exact .inr rfl
  | _ + 2, h => simp at h

/-! No unsequenced conflict in the traces' states: every node has one
operand, except the addition, whose pointer operand touched nothing. -/

theorem nc_val {v : Val} {fp : Footprint} : ¬ ExprConflict (.val v fp) := by
  rintro ⟨_, _, _, _, _, hp, -⟩; cases hp

theorem nc_loc {p : Ptr} {fp : Footprint} : ¬ ExprConflict (.loc p fp) := by
  rintro ⟨_, _, _, _, _, hp, -⟩; cases hp

theorem nc_src {e : Ast.Expr} : ¬ ExprConflict (.src e) := by
  rintro ⟨_, _, _, _, _, hp, -⟩; cases hp

theorem nc_one {n : ExprNode} {ty : QualType} {k : RExpr} (h : ¬ ExprConflict k) : ¬ ExprConflict (.op n ty [k]) := by
  rintro ⟨n', ty', kids, r', e', hp, i, j, ki, kj, hij, hi, hj, hc⟩
  cases hp with
  | here => exact one hij (unseqKids_getElem? hi) (unseqKids_getElem? hj)
  | kid hk hp => obtain rfl := get_single hk; exact h ⟨_, _, _, _, _, hp, i, j, ki, kj, hij, hi, hj, hc⟩

theorem nc_seqd {n : ExprNode} {ty : QualType} {fp : Footprint} {k : RExpr} (h : ¬ ExprConflict k) :
    ¬ ExprConflict (.seqd n ty fp k) := by
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  cases hp with
  | seqd hp => exact h ⟨_, _, _, _, _, hp, hc⟩

theorem nc_pair {n : ExprNode} {ty : QualType} {v : Val} {k : RExpr} (h : ¬ ExprConflict k) :
    ¬ ExprConflict (.op n ty [.val v [], k]) := by
  rintro ⟨n', ty', kids, r', e', hp, i, j, ki, kj, hij, hi, hj, hc⟩
  cases hp with
  | here =>
    replace hi := unseqKids_getElem? hi; replace hj := unseqKids_getElem? hj
    obtain ⟨x, hx, y, hy, -⟩ := hc
    rcases get_pair hi with rfl | rfl
    · simp [RExpr.touched] at hx
    · rcases get_pair hj with rfl | rfl
      · simp [RExpr.touched] at hy
      · match i, j, hi, hj with
        | 1, 1, _, _ => exact hij rfl
        | 0, _, hi, _ => cases hi; simp [RExpr.touched] at hx
        | _, 0, _, hj => cases hj; simp [RExpr.touched] at hy
        | _ + 2, _, hi, _ => simp at hi
  | kid hk hp =>
    rcases get_pair hk with rfl | rfl
    · cases hp
    · exact h ⟨_, _, _, _, _, hp, i, j, ki, kj, hij, hi, hj, hc⟩

theorem nc_wrap {x : RExpr} (h : ¬ ExprConflict x) : ¬ ExprConflict (wrapE x) := nc_one (nc_one (nc_pair h))

theorem nc_inc : ¬ ExprConflict incE := by
  rintro ⟨n, ty, kids, r', e', hp, i, j, ki, kj, hij, hi, hj, hc⟩
  replace hi := unseqKids_getElem? hi; replace hj := unseqKids_getElem? hj
  cases hp with
  | here => exact one hij hi hj
  | kid hk hp => obtain rfl := get_single hk; cases hp

/-- **`a[a[0]++]` with `a[0]` zero, from the increment**: `a[0]++`
gives 0 and the footprint `incA0` (`Red.incDec`, storing 1), the
addition and the indirection carry the footprint to the load
(`Red.ptrAdd`, `Red.deref`), and the load of `a[0]` then has no step:
undefined (`Step.exprUB`). -/
theorem load_clash_steps (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ m₁ m₂, Step L2 E log (.expr (wrapE incE) c k actA stk intObj) none
        (.expr (wrapE (.val (.int 0) incA0)) c k actA stk m₁) ∧
      Step L2 E log (.expr (wrapE (.val (.int 0) incA0)) c k actA stk m₁) none
        (.expr (derefE (.blk 0 0 .whole) incA0) c k actA stk m₂) ∧
      Step L2 E log (.expr (derefE (.blk 0 0 .whole) incA0) c k actA stk m₂) none
        (.expr (loadAt (.blk 0 0 .whole) incA0) c k actA stk m₂) ∧
      Step L2 E log (.expr (loadAt (.blk 0 0 .whole) incA0) c k actA stk m₂) none .wrong := by
  refine ⟨_, _, .exprStep (nc_wrap nc_inc)
      (.of_plug (by rfl) (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 1) rfl .here))))
      (.incDec (pre := false) (inc := true) (r := 1) (c := .int 4 true) (al := 4) (b := 0) (off := 0) (kl := .int)
        (kc := .int) rfl rfl rfl rfl rfl
        (.ofLoad (.mk (resolveAt _ 0 rfl rfl rfl (by decide) (by decide) (by decide)) rfl
          (.int (ints := [0, 0, 0, 0]) (exposeInts _ [0, 0, 0, 0]) rfl)) (by simp)) rfl
        (.mk (.blk rfl rfl .whole rfl (by decide) (aligned_of _ _ _ 0 4 rfl (by decide) (by decide))) rfl (by writable_bytes) rfl)
        (by simp [WriteClash])),
    .exprStep (nc_wrap nc_val) (.of_plug (by rfl) (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))
      (.ptrAdd (noConflict_nil_left _) ?_),
    .exprStep (nc_one (nc_one nc_val)) (.of_plug (by rfl) (.kid (i := 0) rfl .here)) .deref, ?_⟩
  · exact .blk rfl rfl .whole rfl (by decide) (by decide) (by decide)
  · refine .exprUB (r' := loadAt (.blk 0 0 .whole) incA0) (e' := loadAt (.blk 0 0 .whole) incA0) .here
      ⟨by simp [RExpr.done], rfl, rfl⟩ ?_
    rintro ⟨_, _, h₀⟩
    refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
    cases h with
    | defer => exact hnp _ _ rfl
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | load _ hacc hl hc =>
      cases hacc
      cases hl with
      | wide _ hl _ _ _ =>
        cases hl with
        | mk hr _ _ => cases hr with
          | blk => exact hc (by unfold WriteClash Touch.Same; decide)
      | other _ hl =>
      cases hl with
      | mk hr _ _ => cases hr with
        | blk => exact hc (by unfold WriteClash Touch.Same; decide)
    | loadNullptr _ ht => cases ht
    | loadAgg _ _ hc => exact nomatch hc

/-- **`a[(a[0]++, 0)]` with `a[0]` zero, from the increment, is
defined, and reads 1**: the increment stores 1 (`Red.incDec`), the comma
settles its footprint (`Red.commaL`) and passes it on with the value 0
(`Red.intConst`, `Red.valR`), the addition and the indirection carry it
to the load (`Red.ptrAdd`, `Red.deref`), and the load of `a[0]` does not
clash with the settled write. -/
theorem load_comma_steps (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ m₁ m₂ m₃ fp, Step L2 E log (.expr (wrapE (.op commaN intTy [incE])) c k actA stk intObj) none
        (.expr (wrapE (.op commaN intTy [.val (.int 0) incA0])) c k actA stk m₁) ∧
      Step L2 E log (.expr (wrapE (.op commaN intTy [.val (.int 0) incA0])) c k actA stk m₁) none
        (.expr (wrapE (.seqd commaN intTy incA0.settle (.src (ex (.intConst 0))))) c k actA stk m₁) ∧
      Step L2 E log (.expr (wrapE (.seqd commaN intTy incA0.settle (.src (ex (.intConst 0))))) c k actA stk m₁) none
        (.expr (wrapE (.seqd commaN intTy incA0.settle (.val (.int 0) []))) c k actA stk m₁) ∧
      Step L2 E log (.expr (wrapE (.seqd commaN intTy incA0.settle (.val (.int 0) []))) c k actA stk m₁) none
        (.expr (wrapE (.val (.int 0) (incA0.settle ++ []))) c k actA stk m₁) ∧
      Step L2 E log (.expr (wrapE (.val (.int 0) (incA0.settle ++ []))) c k actA stk m₁) none
        (.expr (derefE (.blk 0 0 .whole) (incA0.settle ++ [])) c k actA stk m₂) ∧
      Step L2 E log (.expr (derefE (.blk 0 0 .whole) (incA0.settle ++ [])) c k actA stk m₂) none
        (.expr (loadAt (.blk 0 0 .whole) (incA0.settle ++ [])) c k actA stk m₂) ∧
      Step L2 E log (.expr (loadAt (.blk 0 0 .whole) (incA0.settle ++ [])) c k actA stk m₂) none
        (.expr (.val (.int 1) fp) c k actA stk m₃) := by
  refine ⟨_, _, _, _,
    .exprStep (nc_wrap (nc_one nc_inc))
      (.of_plug (by rfl) (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 1) rfl (.kid (i := 0) rfl .here)))))
      (.incDec (pre := false) (inc := true) (r := 1) (c := .int 4 true) (al := 4) (b := 0) (off := 0) (kl := .int)
        (kc := .int) rfl rfl rfl rfl rfl
        (.ofLoad (.mk (resolveAt _ 0 rfl rfl rfl (by decide) (by decide) (by decide)) rfl
          (.int (ints := [0, 0, 0, 0]) (exposeInts _ [0, 0, 0, 0]) rfl)) (by simp)) rfl
        (.mk (.blk rfl rfl .whole rfl (by decide) (aligned_of _ _ _ 0 4 rfl (by decide) (by decide))) rfl (by writable_bytes) rfl)
        (by simp [WriteClash])),
    .exprStep (nc_wrap (nc_one nc_val))
      (.of_plug (by rfl) (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 1) rfl .here))))
      (.commaL rfl),
    .exprStep (nc_wrap (nc_seqd nc_src))
      (.of_plug (by rfl) (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 1) rfl (.seqd .here)))))
      .intConst,
    .exprStep (nc_wrap (nc_seqd nc_val))
      (.of_plug (by rfl) (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 1) rfl .here))))
      (.valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩)),
    .exprStep (nc_wrap nc_val) (.of_plug (by rfl) (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))
      (.ptrAdd (noConflict_nil_left _) (.blk rfl rfl .whole rfl (by decide) (by decide) (by decide))),
    .exprStep (nc_one (nc_one nc_val)) (.of_plug (by rfl) (.kid (i := 0) rfl .here)) .deref,
    .exprStep (nc_one nc_loc) (.of_plug (by rfl) .here)
      (.load (c := .int 4 true) (al := 4) rfl rfl
        (.ofLoad (.mk (.blk rfl rfl .whole rfl (by decide) (aligned_of _ _ _ 0 4 rfl (by decide) (by decide))) rfl
          (.int (ints := [1, 0, 0, 0]) (exposeInts _ [1, 0, 0, 0]) rfl)) (by simp))
        (by simp [WriteClash, Touch.Same, Footprint.settle, incA0]))⟩

/-! ### Bit-fields -/

/-- **A bit-field load's check is `WriteClash` on each touch of its
footprint**: `BFClash`, stated with the store's footprint
(`bfFoot bf true`), is the same check with the load's (`bfFoot bf
false`), since `WriteClash` looks only at the pending writes in `fp` and
where `t` is. -/
theorem bfClash_read (fp : Footprint) (bf : BitFieldLayout) (b : BlockId) (o : Nat) :
    BFClash fp bf b o ↔ ∃ t ∈ bfFoot bf false b o, WriteClash fp t := by
  simp [BFClash, bfFoot, bfTouch, WriteClash, Touch.Same]

/-! ### Defined -/

/-- **`a[a[0]++]` reading another element is defined**: with `a[0]`
one, the index is 1 and the load reads `a[1]` (offset 4), which the
increment of `a[0]` does not touch. -/
theorem load_other_elem_ok :
    ∃ m', Red ctxA (loadAt (.blk 0 4 .whole) incA0) a21 (.val (.int 0) (incA0 ++ [⟨false, 0, 4, 4, false, false, false, .plain⟩])) m' :=
  ⟨_, .load (c := .int 4 true) (al := 4) rfl rfl
    (.ofLoad (.mk (resolveAt _ 4 rfl rfl rfl (by decide) (by decide) (by decide)) rfl
      (.int (ints := [0, 0, 0, 0]) (exposeInts _ [0, 0, 0, 0]) rfl)) (by simp))
    (by simp [WriteClash, Touch.Same, incA0])⟩

/-- **`a[i++]` is defined**: the increment is to `i` (block 1), the load
of `a[0]` (block 0). -/
theorem load_other_object_ok :
    ∃ m', Red ctxA (loadAt (.blk 0 0 .whole) [⟨false, 1, 0, 4, false, false, false, .plain⟩, ⟨true, 1, 0, 4, false, false, false, .plain⟩]) intObj
      (.val (.int 0) [⟨false, 1, 0, 4, false, false, false, .plain⟩, ⟨true, 1, 0, 4, false, false, false, .plain⟩, ⟨false, 0, 0, 4, false, false, false, .plain⟩]) m' :=
  ⟨_, .load (c := .int 4 true) (al := 4) rfl rfl
    (.ofLoad (.mk (resolveAt _ 0 rfl rfl rfl (by decide) (by decide) (by decide)) rfl
      (.int (ints := [0, 0, 0, 0]) (exposeInts _ [0, 0, 0, 0]) rfl)) (by simp))
    (by simp [WriteClash, Touch.Same])⟩

/-- **`a[(a[0]++, 0)]` is defined**: the comma settles the increment
(`Red.commaL`, `Footprint.settle`), which is then sequenced before the
index's value, hence before the load. -/
theorem load_settled_ok :
    ∃ m', Red ctxA (loadAt (.blk 0 0 .whole) incA0.settle) intObj
      (.val (.int 0) (incA0.settle ++ [⟨false, 0, 0, 4, false, false, false, .plain⟩])) m' :=
  ⟨_, .load (c := .int 4 true) (al := 4) rfl rfl
    (.ofLoad (.mk (resolveAt _ 0 rfl rfl rfl (by decide) (by decide) (by decide)) rfl
      (.int (ints := [0, 0, 0, 0]) (exposeInts _ [0, 0, 0, 0]) rfl)) (by simp))
    (by simp [WriteClash, Touch.Same, Footprint.settle, incA0])⟩

/-- **`(a[0]++, a[a[0]])` is defined**: the comma's first operand is
evaluated alone, and `Red.commaL` keeps its footprint, settled, on the
`.seqd` node, outside the second operand (`Red.valR` merges it into the
comma's value), so the load's designator `a[a[0]]` has only the read of
`a[0]` in its footprint, and the load of `a[1]` (after the increment
from 0) steps. -/
theorem load_after_comma_ok :
    ∃ m', Red ctxA (loadAt (.blk 0 4 .whole) [⟨false, 0, 0, 4, false, false, false, .plain⟩]) intObj
      (.val (.int 0) [⟨false, 0, 0, 4, false, false, false, .plain⟩, ⟨false, 0, 4, 4, false, false, false, .plain⟩]) m' :=
  ⟨_, .load (c := .int 4 true) (al := 4) rfl rfl
    (.ofLoad (.mk (resolveAt _ 4 rfl rfl rfl (by decide) (by decide) (by decide)) rfl
      (.int (ints := [0, 0, 0, 0]) (exposeInts _ [0, 0, 0, 0]) rfl)) (by simp))
    (by simp [WriteClash, Touch.Same])⟩

/-- **A `nullptr_t` load with the store settled is defined**
(`n[((n[0] = nullptr), 0)]`). -/
theorem nullptr_load_settled_ok :
    Red ctxA (.op (.conv .lvalue SemTestsSmallGaps.npVar false false []) SemTestsSmallGaps.npTy
      [.loc (.blk 0 0 .whole) [⟨true, 0, 0, 8, true, false, false, .plain⟩]]) SemTestsSmallGaps.ptrObj
      (.val (.int 0) [⟨true, 0, 0, 8, true, false, false, .plain⟩, ⟨false, 0, 0, 8, false, false, false, .plain⟩])
      (SemTestsSmallGaps.ptrObj.commit (.blk 0 0 .whole) true) := by
  refine .loadNullptr rfl rfl (.mk (blk := SemTestsSmallGaps.B0) (.blk rfl rfl .whole rfl (by decide)
    (aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))) rfl ?_) (by simp [WriteClash])
  exact Mem.Decode.int (s := false) (n := 8) (ints := [0, 0, 0, 0, 0, 0, 0, 0])
    (exposeInts _ [0, 0, 0, 0, 0, 0, 0, 0]) rfl

/-- **A volatile load with the write settled is defined** (`v[(v[1]++,
1)]`, the update of `v[1]` settled): it reads 7, the value `v[1]` holds
in the fixture. -/
theorem vol_load_settled_ok :
    VolStep SemTestsVolatile.L (vLoad [⟨true, 0, 4, 4, true, false, false, .plain⟩]) v7 (.vol false 20 (.mk 32 7))
      (.val (.int 7) [⟨true, 0, 4, 4, true, false, false, .plain⟩, ⟨false, 0, 4, 4, false, false, false, .plain⟩]) v7 :=
  .load (c := .int 4 true) (al := 4) (b := 0) (off := 4) (base := 16) rfl rfl
    (.ofLoad (.mk (SemTestsVolatile.resolve4 (Nat.le_refl _)) rfl SemTestsVolatile.decode7) (by simp))
    (by simp [WriteClash]) (SemTestsVolatile.reveal16 (off := 4)) (.int rfl)

end VerifiedCC.C.SemTestsLoadClash
