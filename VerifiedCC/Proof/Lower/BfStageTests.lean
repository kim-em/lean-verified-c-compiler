/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.BfHeadTests
import VerifiedCC.Proof.Lower.MidStep
import VerifiedCC.Proof.Lower.ExprMidEnterBf
import VerifiedCC.Proof.Lower.MatchTests

/-!
# Concrete fixtures of the bit-field stages and entry (BF-4b-iii-d)

docs/design/BITFIELDS.md, BF-4b-iii-d: the stage and entry lemmas of the
bit-field compound assignment and `++`/`--` (BF-4b-iii-c-1) and the
stage's step in the expression match (`BfMidH.step`, BF-4b-iii-c-2),
applied to concrete states, as `BfHeadTests` (whose setting this file
shares). Where a lemma's conclusion is C's step or C going wrong, the
fixture states the branch that holds: for C's step, the branch built
concretely beside the lemma's instance (C going wrong is not refuted,
which would need every `RedUB` refuted); for C going wrong, C's lack of
a reduction, and where the lemma also allows C's catch-up (C5's `Ent`,
C7's `MidOut`), that alternative excluded.

* C1 `bfRead_placed`: a read whose value depends on the placement.
* C2 the stuck stages: an indeterminate read, an `int` overflow, a
  read-only `bfstore`.
* C3 `bfStage_store`: `s.b += 1` from 31 giving 0, and the conflict of
  `s.b += (s.b = 3, 4)` after its right operand.
* C4 `bfIncStage_store`: `s.b++` from 31, postfix 31, prefix 0, and a
  clash.
* C5 `enter_bfcompound` with a settled indeterminate right operand.
* C6 `enter_bfincDec`'s stuck explanations: a null or short pointer, and
  a volatile object.
* C7 `BfMidH.step` at the `bfstore`: `MidOut`'s done case with the
  read-back to run, and that case concretely.
-/

namespace VerifiedCC.Proof.Lower.BfStageTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.C.SemTests (T intTy blk0 mem1)
open VerifiedCC.C.SemTestsBitfields (X P sE fE bfL ex memB blkB bfA bfB cs s1Members bfAt bfRead_ints uintTy
  afterStore undefMem noConflict_nil)
open VerifiedCC.Proof.Lower.BfHeadTests (G ρq p0 q0 EX accA accB noVol_B volFree_B memVS blkVS bfAtVS resolve0 noVol_U
  touchVS volHitVS bfAtB NoRedAt noRedAt_op noRedAt_desig noRedAt_val noRedAt_rstar)

/-! ### The setting

`s.b += y` and `s.b++` (`unsigned b:5`, lowered `.int .b32 false`), the
computation in `int`; `s.a += y` (`int a:3`). The lowered `bfload` reads
the field into temporary 1 (`n₂ = 1`), the three `set`s fill 2, 3 and 4,
the `bfstore` stores 4 and the read-back reads into 5. Temporary 0
holds `s`'s address. -/

/-- `s.b`'s `struct S1` designation in `memB bs`. -/
theorem bfAtB' (bs : List Nat) (w : Bool) : C.BFAt (X.L.comps X.act.unit) (memB bs w) 0 1 q0 bfB 0 0 :=
  bfAt 0 1 bfB s1Members[1]! .uint bs w rfl rfl rfl rfl

theorem wrB (bs : List Nat) : (blkB bs).BFWritable bfB 0 :=
  (show (blkB [] true).BFWritable bfB 0 by bf_writable)

/-- The computation of `+= y` in `int`, its left operand in temporary 2. -/
def erY (y : Int) : Expr (.int .b32 true) := .bin .add (.temp ⟨2⟩) (constOf .b32 true y)
def vrY (y : Int) : AExpr := ⟨.int .b32 true, constOf .b32 true y⟩

theorem harY (y : Int) : ArithR .add ⟨.int .b32 true, .temp ⟨1 + 1⟩⟩ (vrY y) ⟨.int .b32 true, erY y⟩ := .bin rfl rfl

/-- The types of `s.b += y` and `s.b++`. -/
theorem compTyB : CompTy T #[] (.signed 32) (fE 0 1 uintTy) intTy .usualArith .assign .b32 .b32 false true .uint .int :=
  ⟨.inl rfl, rfl, rfl, rfl, KindR.signed (w := .b32), by decide, by decide, by decide⟩
theorem incTyB : IncTy T #[] (.signed 32) (fE 0 1 uintTy) intTy .b32 .b32 false true .uint .int :=
  ⟨.inl rfl, rfl, rfl, rfl, KindR.signed (w := .b32), by decide, by decide⟩
theorem compTyA : CompTy T #[] (.signed 32) (fE 0 0 intTy) intTy .usualArith .assign .b32 .b32 true true .int .int :=
  ⟨.inl rfl, rfl, rfl, rfl, KindR.signed (w := .b32), by decide, by decide, by decide⟩

def one : Ast.Expr := ex (.intConst 1) intTy

/-- C's `s.b += y`, its right operand's footprint `f₂`. -/
abbrev cmpB (y : Int) (f₂ : C.Footprint := []) : C.RExpr :=
  bfcompRedex .add (.signed 32) (fE 0 1 uintTy) one intTy .usualArith .assign false intTy sE 0 1 uintTy q0 [] y f₂

/-- C's `s.b++` (`pre`: `++s.b`), its designator's footprint `fp`. -/
abbrev incB (pre : Bool) (fp : C.Footprint := []) : C.RExpr :=
  bfincRedex pre true (fE 0 1 uintTy) (.signed 32) intTy false uintTy sE 0 1 uintTy q0 fp

/-- The temporaries at the `bfstore` of `s.b += y` (or `s.b++`, `y = 1`)
from `b = xi`: `xi`, it in `int`, the sum `z`, it converted back. -/
def ρSt (xi z : Int) : Cfg.Temps :=
  ((((ρq q0).set ⟨.int .b32 false, ⟨1⟩⟩ (.int xi)).set ⟨.int .b32 true, ⟨2⟩⟩ (.int (convTo .b32 true xi))).set
    ⟨.int .b32 true, ⟨3⟩⟩ (.int z)).set ⟨.int .b32 false, ⟨4⟩⟩ (.int (convTo .b32 false z))

def stB : Instr := .bfstore p0 (.temp (⟨1 + 3⟩ : Temp (.int .b32 false))) bfB 16 false

/-- **The stage at the `bfstore`** of `s.b += 1` and `s.b += 4` with `b`
reading 31. -/
theorem stage_store1 :
    BfCompStage G (ρq q0) 1 p0 bfB 16 (w := .b32) (s := false) (erY 1) (.int 31)
      (bfFin 1 p0 bfB 16 .b32 false) (ρSt 31 32) := .s₄ rfl rfl
theorem stage_store4 :
    BfCompStage G (ρq q0) 1 p0 bfB 16 (w := .b32) (s := false) (erY 4) (.int 31)
      (bfFin 1 p0 bfB 16 .b32 false) (ρSt 31 35) := .s₄ rfl rfl

theorem rd31 : ((memB [248]).commit q0 true).BFRead bfB 0 0 (memB [248]) (.int 31) := bfRead_ints rfl rfl (by decide)

theorem wr_b (bs : List Nat) (z : Int) (h : VerifiedCC.C.SemTestsBitfields.allInts
      (C.bfKept bfB 0 (C.Mem.bfBytes (blkB bs) bfB 0)) = true) :
    ((memB bs).commit q0 true).BFWrite bfB 0 0 z (afterStore bs bfB z [0]) :=
  .mk rfl (VerifiedCC.C.SemTestsBitfields.exposeFrags_ints _ _ h) rfl rfl

theorem stB_step (xi z : Int) (bs : List Nat) (h : VerifiedCC.C.SemTestsBitfields.allInts
      (C.bfKept bfB 0 (C.Mem.bfBytes (blkB bs) bfB 0)) = true) :
    InstrStep G (ρSt xi z) stB (memB bs) (ρSt xi z) (afterStore bs bfB (convTo .b32 false z) [0]) :=
  bfstore_sim accB (bfAtB' bs true) rfl (wrB bs) (noVol_B _ _ _ _) (wr_b bs _ h) rfl rfl (.inl rfl)

/-! ### C3: `bfStage_store`

`s.b += 1` with `b` holding 31 (byte `248`): 32, which the field holds
as 0. `bfStage_store` at the `bfstore` gives C's step or C going wrong;
its step branch holds, with the stored 32, C's value 0
(`Red.bfCompound`) and the write the read-back reads 0 from.
`s.b += (s.b = 3, 4)`, at the compound's redex: the right operand has
stored 3 (byte `24`; C17 6.5.17p2), and has given 4, its store settled
by the comma only within it; that store conflicts with the compound's
read of `b` (C17 6.5p2, 6.5.16.2p3; `BFCompoundNoConflict`), so C has no
reduction; the `bfstore` steps (storing 7), and `bfStage_store` gives C
going wrong. -/

/-- `bfStage_store`'s step branch at the `bfstore` of `s.b += y` from
`memB bs` (temporaries `ρ`, the stored temporary holding `z'`, C's redex
`e`, the memory after `m₄`). -/
def CompDone (ρ : Cfg.Temps) (bs : List Nat) (e : C.RExpr) (z' : Int) (m₄ : C.Mem) : Prop :=
  (Expr.temp (⟨1 + 3⟩ : Temp (.int .b32 false))).eval G ρ = some (.int z') ∧
    C.BFAt (X.L.comps X.act.unit) (memB bs) 0 1 q0 bfB 0 0 ∧
    NoVolHit (memB bs) 0 (0 + C.bfCoverOff bfB) (C.bfCoverLen bfB) ∧
    ((memB bs).commit q0 true).BFWrite bfB 0 0 z' m₄ ∧
    C.Red X e (memB bs) (.val (.int (C.bfWrap bfB z')) (C.bfFoot bfB false 0 0 ++ C.bfFoot bfB true 0 0)) m₄

/-- **C3, success**: `bfStage_store`'s instance; its step branch, built;
the stored value there is 32 and C's value 0; the read-back reads 0. -/
theorem compound_success :
    InstrStep G (ρSt 31 32) stB (memB [248]) (ρSt 31 32) (afterStore [248] bfB 32 [0]) ∧
    ((∃ z', CompDone (ρSt 31 32) [248] (cmpB 1) z' (afterStore [248] bfB 32 [0])) ∨
      C.RedWrong X (cmpB 1) (memB [248])) ∧
    CompDone (ρSt 31 32) [248] (cmpB 1) 32 (afterStore [248] bfB 32 [0]) ∧
    (∀ z', CompDone (ρSt 31 32) [248] (cmpB 1) z' (afterStore [248] bfB 32 [0]) → z' = 32 ∧ C.bfWrap bfB z' = 0) ∧
    InstrStep G (ρSt 31 32) (.bfload (⟨1 + 4⟩ : Temp (.int .b32 false)) p0 bfB 16) (afterStore [248] bfB 32 [0])
      ((ρSt 31 32).set ⟨.int .b32 false, ⟨1 + 4⟩⟩ (.int 0)) (afterStore [248] bfB 32 [0]) := by
  have hs := stB_step 31 32 [248] rfl
  refine ⟨hs, ?_, ⟨rfl, bfAtB' [248] true, noVol_B _ _ _ _, wr_b [248] 32 rfl,
      VerifiedCC.C.SemTestsBitfields.bf_compound_wraps.1⟩, fun z' ⟨he, _⟩ => ?_,
    bfreadback_sim accB (bfAtB' [248] true) (noVol_B _ _ _ _) (wr_b [248] 32 rfl) rfl _⟩
  · exact (bfStage_store (L := X.L) (A := X.act) rfl compTyB rfl rfl accB ⟨_, rfl⟩ (harY 1) .const rfl rfl
      (.temp (by decide)) (bfAtB' [248] true) (noVol_B _ _ _ _) rd31 stage_store1 rfl hs
      (x' := sE) (f₁ := []) (f₂ := []) (r := one) (fe := false) (ty := intTy)).imp (fun ⟨_, z', h⟩ => ⟨z', h⟩) id
  · have h32 : (Expr.temp (⟨1 + 3⟩ : Temp (.int .b32 false))).eval G (ρSt 31 32) = some (.int 32) := rfl
    rw [h32] at he
    injection he with he; injection he with he; subst he
    exact ⟨rfl, by decide⟩

def wr3 : C.Footprint := [{ C.bfTouch bfB true 0 0 with settled := true }]

/-- The stage at the `bfstore` of `s.b += (s.b = 3, 4)`, `b` reading 3. -/
theorem stage_store_c :
    BfCompStage G (ρq q0) 1 p0 bfB 16 (w := .b32) (s := false) (erY 4) (.int 3)
      (bfFin 1 p0 bfB 16 .b32 false) (ρSt 3 7) := .s₄ rfl rfl

theorem rd3 : ((memB [24]).commit q0 true).BFRead bfB 0 0 (memB [24]) (.int 3) := bfRead_ints rfl rfl (by decide)

theorem noRed_conflict : ¬ ∃ r' m', C.Red X (cmpB 4 wr3) (memB [24]) r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | bfCompound _ hat _ _ hnc =>
    obtain ⟨mb, _, _, hm, hbf, _, _, hr⟩ := hat
    cases hr
    have e : C.memberOf (X.L.comps X.act.unit) 0 1 = some s1Members[1]! := rfl
    obtain rfl := Option.some.inj (e.symm.trans hm); cases hbf
    exact hnc.2 (by decide)
  | bfFCompound _ _ _ _ _ _ _ hf => simp [C.arithFltOf] at hf

/-- **C3, conflict.** -/
theorem compound_conflict :
    InstrStep G (ρSt 3 7) stB (memB [24]) (ρSt 3 7) (afterStore [24] bfB 7 [0]) ∧
    (¬ ∃ r' m', C.Red X (cmpB 4 wr3) (memB [24]) r' m') ∧ C.RedWrong X (cmpB 4 wr3) (memB [24]) := by
  have hs := stB_step 3 7 [24] rfl
  refine ⟨hs, noRed_conflict, ?_⟩
  rcases bfStage_store (L := X.L) (A := X.act) rfl compTyB rfl rfl accB ⟨_, rfl⟩ (harY 4) .const rfl rfl
      (.temp (by decide)) (bfAtB' [24] true) (noVol_B _ _ _ _) rd3 stage_store_c rfl hs
      (x' := sE) (f₁ := []) (f₂ := wr3) (r := one) (fe := false) (ty := intTy) with ⟨_, _, _, _, _, _, hr⟩ | hw
  · exact absurd ⟨_, _, hr⟩ noRed_conflict
  · exact hw

/-! ### C4: `bfIncStage_store`

`s.b++` with `b` holding 31: 32, stored as 0. `bfIncStage_store`'s step
branch holds for both forms: the postfix form's value is the read one,
31, held in the `bfload`'s temporary 1, which the read-back leaves; the
prefix form's the stored one, 0, which the read-back puts in temporary
5. With the unsettled write of another `s.b++` in the
designator's footprint, the store clashes (`BFClash`): C has no step,
and `bfIncStage_store` gives C going wrong. -/

theorem stage_inc :
    BfCompStage G (ρq q0) 1 p0 bfB 16 (w := .b32) (s := false) (incEr true 1 .b32 true) (.int 31)
      (bfFin 1 p0 bfB 16 .b32 false) (ρSt 31 32) := .s₄ rfl rfl

theorem red_inc (pre : Bool) :
    C.Red X (incB pre) (memB [248]) (.val (.int (if pre then 0 else 31)) (C.bfFoot bfB false 0 0 ++ C.bfFoot bfB true 0 0))
      (afterStore [248] bfB 32 [0]) := by
  cases pre <;>
  exact C.Red.bfIncDec (bty := uintTy) (blk := blkB [248]) (kl := .uint) (kc := .int) (s := true) (w := 32) (r := 32) (v := 31) rfl
    (bfAt 0 1 bfB s1Members[1]! .uint [248] true rfl rfl rfl rfl) rfl (wrB [248]) rfl rfl rfl rd31 (by decide)
    (.mk rfl (VerifiedCC.C.SemTestsBitfields.exposeFrags_ints _ _ rfl) rfl rfl) (by decide)

def clashFp : C.Footprint := C.bfFoot bfB false 0 0 ++ C.bfFoot bfB true 0 0

theorem noRed_clash (pre : Bool) : ¬ ∃ r' m', C.Red X (incB pre clashFp) (memB [248]) r' m' := by
  rintro ⟨r', m', h⟩
  obtain ⟨bf', b, o, _, _, _, _, _, _, _, _, hat, _, _, _, _, _, _, _, _, hcl, _⟩ := red_bfIncDec_inv h
  obtain ⟨mb, _, _, hm, hbf, _, _, hr⟩ := hat
  have e : C.memberOf (X.L.comps X.act.unit) 0 1 = some s1Members[1]! := rfl
  obtain rfl := Option.some.inj (e.symm.trans hm); cases hbf; cases hr
  exact hcl (by decide)

/-- `bfIncStage_store`'s step branch at the `bfstore` of `s.b++` (`pre`:
`++s.b`) from 31 in `memB [248]`. -/
def IncDone (pre : Bool) (z' : Int) (m₄ : C.Mem) : Prop :=
  (Expr.temp (⟨1 + 3⟩ : Temp (.int .b32 false))).eval G (ρSt 31 32) = some (.int z') ∧
    C.BFAt (X.L.comps X.act.unit) (memB [248]) 0 1 q0 bfB 0 0 ∧
    NoVolHit (memB [248]) 0 (0 + C.bfCoverOff bfB) (C.bfCoverLen bfB) ∧
    ((memB [248]).commit q0 true).BFWrite bfB 0 0 z' m₄ ∧
    (Expr.temp (⟨1⟩ : Temp (.int .b32 false))).eval G (ρSt 31 32) = some (.int 31) ∧
    C.Red X (incB pre) (memB [248]) (.val (if pre then .int (C.bfWrap bfB z') else .int 31)
      (C.bfFoot bfB false 0 0 ++ C.bfFoot bfB true 0 0)) m₄

/-- The temporaries after the read-back of `s.b++`. -/
def ρRB : Cfg.Temps := (ρSt 31 32).set ⟨.int .b32 false, ⟨1 + 4⟩⟩ (.int 0)

/-- **C4**: `bfIncStage_store`'s instance for both forms and its step
branch, built; the read-back, leaving 31 in temporary 1 (the postfix
result) and 0 in temporary 5 (the prefix one); and the clash. -/
theorem incdec_store :
    InstrStep G (ρSt 31 32) stB (memB [248]) (ρSt 31 32) (afterStore [248] bfB 32 [0]) ∧
    (∀ pre, (∃ z', IncDone pre z' (afterStore [248] bfB 32 [0])) ∨ C.RedWrong X (incB pre) (memB [248])) ∧
    (∀ pre, IncDone pre 32 (afterStore [248] bfB 32 [0])) ∧
    InstrStep G (ρSt 31 32) (.bfload (⟨1 + 4⟩ : Temp (.int .b32 false)) p0 bfB 16) (afterStore [248] bfB 32 [0])
      ρRB (afterStore [248] bfB 32 [0]) ∧
    (Expr.temp (⟨1⟩ : Temp (.int .b32 false))).eval G ρRB = some (.int 31) ∧
    (Expr.temp (⟨1 + 4⟩ : Temp (.int .b32 false))).eval G ρRB = some (.int 0) ∧
    (∀ pre, (¬ ∃ r' m', C.Red X (incB pre clashFp) (memB [248]) r' m') ∧
      C.RedWrong X (incB pre clashFp) (memB [248])) := by
  have hs := stB_step 31 32 [248] rfl
  refine ⟨hs, fun pre => ?_, fun pre => ⟨rfl, bfAtB' [248] true, noVol_B _ _ _ _, wr_b [248] 32 rfl, rfl, ?_⟩,
    bfreadback_sim accB (bfAtB' [248] true) (noVol_B _ _ _ _) (wr_b [248] 32 rfl) rfl _, rfl, rfl,
    fun pre => ⟨noRed_clash pre, ?_⟩⟩
  · exact (bfIncStage_store (L := X.L) (A := X.act) (pre := pre) (fe := false) (ty := uintTy) (x' := sE) (fp := [])
      incTyB rfl rfl accB ⟨_, rfl⟩ rfl (.temp (by decide)) (bfAtB' [248] true) (noVol_B _ _ _ _) rd31 stage_inc rfl
      hs).imp (fun ⟨_, z', h⟩ => ⟨z', h⟩) id
  · cases pre
    · exact red_inc false
    · exact red_inc true
  · rcases bfIncStage_store (L := X.L) (A := X.act) (pre := pre) (fe := false) (ty := uintTy) (x' := sE) (fp := clashFp)
        incTyB rfl rfl accB ⟨_, rfl⟩ rfl (.temp (by decide)) (bfAtB' [248] true) (noVol_B _ _ _ _) rd31 stage_inc rfl
        hs with ⟨_, _, _, _, _, _, _, hr⟩ | hw
    · exact absurd ⟨_, _, hr⟩ (noRed_clash pre)
    · exact hw

/-! ### C7: `BfMidH.step` at the `bfstore`

C3's `s.b += 1` as the expression match holds it (`BfMidH.compound`,
`MidHAt.bf`'s state): the `bfstore`'s step is `MidOut`'s done case,
the read-back still to run (`BfReadBack`), or C goes wrong; no stage is
left (`MatchTests.midHAt_not_readBack`). The done case holds, with value
0, the field's read and write footprint, and the read-back reading 0
into temporary 5. -/

theorem midH_store :
    BfMidH G (ρq q0) (memB [248]) Target.x86_64_linux (X.L.enums X.act.unit) (X.L.comps X.act.unit) (cmpB 1) 1
      (ρSt 31 32) (memB [248]) (bfFin 1 p0 bfB 16 .b32 false) (some ⟨.int .b32 false, .temp ⟨1 + 4⟩⟩) (1 + 5) :=
  .compound compTyB rfl accB ⟨_, rfl⟩ (harY 1) .const rfl rfl (.temp (by decide)) (Nat.le_refl _) (bfAtB' [248] true)
    (noVol_B _ _ _ _) rd31 stage_store1 (C.Mem.MemEq.refl _)

/-- **C7.** -/
theorem midH_store_step :
    (∃ v fp mC', C.Red X (cmpB 1) (memB [248]) (.val v fp) mC' ∧ C.Mem.MemEq mC' (afterStore [248] bfB 32 [0]) ∧
      BfReadBack G (ρSt 31 32) mC' v [.instr (.bfload (⟨1 + 4⟩ : Temp (.int .b32 false)) p0 bfB 16)]
        (some ⟨.int .b32 false, .temp ⟨1 + 4⟩⟩) 1 (1 + 5)) ∨ C.RedWrong X (cmpB 1) (memB [248]) := by
  rcases (midH_store.step (fl := false) (L := X.L) (A := X.act) rfl).1 _ _ (stB_step 31 32 [248] rfl) with
    ⟨-, hM⟩ | ⟨v, fp, mC', hr, hm, hd, -⟩ | hw
  · exact (MatchTests.midHAt_not_readBack hM).elim
  · exact .inl ⟨v, fp, mC', hr, hm, hd.resolve_left (by simp)⟩
  · exact .inr hw

/-- C7's read-back: the `bfload` into temporary 5 from the memory after
the store, every step of it keeping the memory and giving 0. -/
theorem readBack_store :
    BfReadBack G (ρSt 31 32) (afterStore [248] bfB 32 [0]) (.int 0)
      [.instr (.bfload (⟨1 + 4⟩ : Temp (.int .b32 false)) p0 bfB 16)] (some ⟨.int .b32 false, .temp ⟨1 + 4⟩⟩) 1 (1 + 5) :=
  ⟨1 + 4, 1 + 4, p0, bfB, 16, .b32, false, rfl, rfl, fun ρ' m' h => by
      obtain ⟨rfl, rfl⟩ := bfreadback_det accB (bfAtB' [248] true) (noVol_B _ _ _ _) (wr_b [248] 32 rfl) rfl _ h
      exact ⟨rfl, rfl⟩,
    ⟨_, _, bfreadback_sim accB (bfAtB' [248] true) (noVol_B _ _ _ _) (wr_b [248] 32 rfl) rfl _⟩,
    TyOK.int (by decide), by decide, by decide, by decide⟩

/-- **C7, the done case**, concretely. -/
theorem midH_store_done :
    C.Red X (cmpB 1) (memB [248]) (.val (.int 0) (C.bfFoot bfB false 0 0 ++ C.bfFoot bfB true 0 0))
      (afterStore [248] bfB 32 [0]) ∧
    C.Mem.MemEq (afterStore [248] bfB 32 [0]) (afterStore [248] bfB 32 [0]) ∧
    BfReadBack G (ρSt 31 32) (afterStore [248] bfB 32 [0]) (.int 0)
      [.instr (.bfload (⟨1 + 4⟩ : Temp (.int .b32 false)) p0 bfB 16)] (some ⟨.int .b32 false, .temp ⟨1 + 4⟩⟩) 1 (1 + 5) :=
  ⟨VerifiedCC.C.SemTestsBitfields.bf_compound_wraps.1, C.Mem.MemEq.refl _, readBack_store⟩

/-! ### C2: the stuck stages

Each a `BfMidH` state whose next instruction has no step, so that
`BfMidH.step` makes the redex wrong (through `bfStage_stuck` and
`bfcompound_wrong`): an indeterminate read (`s.b += 1`, `s`'s bytes
indeterminate), whose conversion to `int` has no value; `s.a += y`
with `a` holding 1 and the right operand settled at `INT_MAX` (the
redex's source operand, `one`, only metadata), whose sum overflows
`int` (C17 6.5p5); and `s.b += 1` through an unqualified lvalue whose
object's storage is read-only (the backing block not writable; C17
6.7.3p7, as by a cast away of `const`, not the constraint violation of
6.5.16p2), whose `bfstore` cannot write. -/

theorem bfAtUB : C.BFAt (X.L.comps X.act.unit) undefMem 0 1 q0 bfB 0 0 :=
  ⟨s1Members[1]!, 16, .uint, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by simp [blk0]) (fun _ _ => Nat.mod_one _)⟩

theorem rdU : (undefMem.commit q0 true).BFRead bfB 0 0 undefMem .undef :=
  (show C.bfVal bfB (undefMem.intBytes (C.Mem.bfBytes (blk0 (X.L.declTy 0 VerifiedCC.C.SemTestsBitfields.s1Ty) 16 8
      (.object true) .unit none false .undef) bfB 0)) = .undef by decide) ▸ .mk rfl (.other (fun _ _ h => nomatch h) .nil)

/-- The first `set` of `s.b += 1` from an indeterminate read. -/
def set₁ : Instr := .set (⟨1 + 1⟩ : Temp (.int .b32 true)) (.conv (.temp (⟨1⟩ : Temp (.int .b32 false))))

theorem stuck_undef_set : ¬ ∃ ρ' m', InstrStep G (compT₁ (ρq q0) 1 .undef .b32 false) set₁ undefMem ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | set he =>
    have : (Expr.conv (.temp (⟨1⟩ : Temp (.int .b32 false))) : Expr (.int .b32 true)).eval G
        (compT₁ (ρq q0) 1 .undef .b32 false) = none := rfl
    rw [this] at he; cases he

/-- **C2, an indeterminate read.** -/
theorem stuck_undef : C.RedWrong X (cmpB 1) undefMem :=
  ((BfMidH.compound (G := G) (ρ₀ := ρq q0) (m := undefMem) (a := p0) (n₂ := 1) (T := Target.x86_64_linux) (es := X.L.enums X.act.unit)
    (cs := X.L.comps X.act.unit) compTyB rfl accB ⟨_, rfl⟩ (harY 1) .const rfl rfl (.temp (by decide)) (Nat.le_refl _)
    bfAtUB (noVol_U _ _) rdU .s₁ (C.Mem.MemEq.refl _)).step (fl := false) (L := X.L) (A := X.act) rfl).2 stuck_undef_set

/-- C's `s.a += y`. -/
abbrev cmpA (y : Int) : C.RExpr :=
  bfcompRedex .add (.signed 32) (fE 0 0 intTy) one intTy .usualArith .assign false intTy sE 0 0 intTy q0 [] y []

def ρOvf : Cfg.Temps := (compT₁ (ρq q0) 1 (.int 1) .b32 true).set ⟨.int .b32 true, ⟨1 + 1⟩⟩ (.int (convTo .b32 true 1))

theorem stuck_ovf_set : ¬ ∃ ρ' m', InstrStep G ρOvf (.set (⟨1 + 2⟩ : Temp (.int .b32 true)) (erY 2147483647)) (memB [1]) ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | set he =>
    have : (erY 2147483647).eval G ρOvf = none := rfl
    rw [this] at he; cases he

theorem rd1 : ((memB [1]).commit q0 true).BFRead bfA 0 0 (memB [1]) (.int 1) := bfRead_ints rfl rfl (by decide)

/-- **C2, an overflow**, through `bfStage_stuck` (no completion of the
read) and `BfMidH.step`. -/
theorem stuck_ovf :
    (¬ ∃ blk xi z m₄, (memB [1]).blocks 0 = some blk ∧ blk.BFWritable bfA 0 ∧ C.Val.int 1 = .int xi ∧
      C.intArith .add true (Bits.b32).n (convTo .b32 true xi) 2147483647 = some z ∧
      (memB [1]).BFWrite bfA 0 0 (convTo .b32 true z) m₄) ∧
    C.RedWrong X (cmpA 2147483647) (memB [1]) := by
  have hst : BfCompStage G (ρq q0) 1 p0 bfA 16 (w := .b32) (s := true) (erY 2147483647) (.int 1)
      (compSetsW 1 (wl := .b32) (sl := true) (erY 2147483647) (bfFin 1 p0 bfA 16 .b32 true)).tail ρOvf := .s₂ rfl
  exact ⟨bfStage_stuck (L := X.L) (A := X.act) accA (harY 2147483647) .const rfl rfl (.temp (by decide))
      (bfAtB [1] true) (noVol_B _ _ _ _) rd1 hst rfl stuck_ovf_set,
    ((BfMidH.compound (G := G) (ρ₀ := ρq q0) (m := memB [1]) (a := p0) (n₂ := 1) (T := Target.x86_64_linux) (es := X.L.enums X.act.unit)
      (cs := X.L.comps X.act.unit) (r := one) (ty := intTy) (x := sE) (f₁ := []) (f₂ := []) (fe := false) compTyA rfl accA
      ⟨_, rfl⟩ (harY 2147483647) .const rfl rfl (.temp (by decide)) (Nat.le_refl _) (bfAtB [1] true) (noVol_B _ _ _ _) rd1
      hst (C.Mem.MemEq.refl _)).step (fl := false) (L := X.L) (A := X.act) rfl).2 stuck_ovf_set⟩

theorem rd31c : ((memB [248] false).commit q0 true).BFRead bfB 0 0 (memB [248] false) (.int 31) :=
  bfRead_ints rfl rfl (by decide)

theorem stuck_ro_store : ¬ ∃ ρ' m', InstrStep G (ρSt 31 32) stB (memB [248] false) ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | bfstore _ hp _ _ hr hb hw =>
    cases hp; obtain ⟨rfl, rfl⟩ := resolve0 hr
    simp [memB, VerifiedCC.C.SemTests.mem1] at hb; subst hb
    simp [blkB, blk0, C.Block.BFWritable, C.Block.WritableAt, C.Block.isWritable] at hw

/-- **C2, a read-only `bfstore`.** -/
theorem stuck_readonly : C.RedWrong X (cmpB 1) (memB [248] false) :=
  ((BfMidH.compound (G := G) (ρ₀ := ρq q0) (m := memB [248] false) (a := p0) (n₂ := 1) (T := Target.x86_64_linux)
    (es := X.L.enums X.act.unit) (cs := X.L.comps X.act.unit) compTyB rfl accB ⟨_, rfl⟩ (harY 1) .const rfl rfl
    (.temp (by decide)) (Nat.le_refl _) (bfAtB' [248] false) (noVol_B _ _ _ _) rd31c stage_store1
    (C.Mem.MemEq.refl _)).step (fl := false) (L := X.L) (A := X.act) rfl).2 stuck_ro_store

/-! ### C5: the entry with a right operand that is no integer

`s.b += <r>` with the right operand settled indeterminate (`.undef`, in
temporary 1, `n₂ = 2`; the redex's source operand, `one`, only
metadata): the lowered `bfload` reads 31 into temporary 2, keeping the
memory; C has no reduction (`Red.bfCompound` asks an integer right
operand), and nothing in the redex steps, so the entry
(`enter_bfcompound`) at that step is C going wrong: its other
alternative, C reaching a `BfMidH` stage, would need an integer right
operand. -/

def erT : Expr (.int .b32 true) := .bin .add (.temp ⟨2 + 1⟩) (.temp ⟨1⟩)
def vrT : AExpr := ⟨.int .b32 true, .temp ⟨1⟩⟩

/-- `s.b += x`, `x` indeterminate. -/
abbrev cmpU : C.RExpr :=
  .op (.compoundAssign .add (.signed 32) (fE 0 1 uintTy) one intTy .usualArith .assign false) intTy
    [.op (.bitField sE 0 1) uintTy [.loc q0 []], .val .undef []]

theorem volOK_B (bs : List Nat) (i : Nat) (bf : BitFieldLayout) (k : C.RExpr) :
    BfLoadVolOK X.L X.act G (ρq q0) (memB bs) sE 0 i k p0 bf := fun q _ b o _ hq hat => by
  cases hq; obtain ⟨_, _, _, _, _, _, _, hr⟩ := hat; obtain ⟨rfl, rfl⟩ := resolve0 hr
  exact .inl (noVol_B _ _ _ _)

theorem noRed_cmpU : ¬ ∃ r' m', C.Red X cmpU (memB [248]) r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | bfFCompound _ _ _ _ _ _ _ hf => simp [C.arithFltOf] at hf

theorem noRedAt_cmpU : NoRedAt (memB [248]) cmpU :=
  noRedAt_op (fun r' m' h => noRed_cmpU ⟨_, _, h⟩) (by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact noRedAt_desig
    · exact noRedAt_val)

/-- **C5.** -/
theorem enter_undef_rhs :
    InstrStep G (ρq q0) (.bfload (⟨2⟩ : Temp (.int .b32 false)) p0 bfB 16) (memB [248])
      ((ρq q0).set ⟨.int .b32 false, ⟨2⟩⟩ (.int 31)) (memB [248]) ∧
    (¬ ∃ r' m', C.Red X cmpU (memB [248]) r' m') ∧
    Wrongs X.L X.act cmpU (memB [248]) := by
  have hen := enter_bfcompound (L := X.L) (a := X.act) (G := G) (ρ := ρq q0) (m := memB [248]) (T := T) (es := #[])
    (op := .add) (yv := .undef) (f₁ := []) (f₂ := []) (n₀ := 2) (n₂ := 2) (a' := p0) (q := q0) (x := sE) (rv := one) (ty := intTy)
    (fe := false) (vr := vrT) (er := erT) (mL := memB [248]) rfl compTyB rfl accB ⟨_, rfl⟩ (.bin rfl rfl)
    (.temp (by decide)) (.temp (by decide)) (Nat.le_refl _) rfl (show ValR G (ρq q0) .undef (some vrT) from ⟨rfl, by simp [TyOK, vrT]⟩) (C.Mem.MemEq.refl _)
    (volOK_B [248] 1 bfB _)
  have hs : InstrStep G (ρq q0) (.bfload (⟨2⟩ : Temp (.int .b32 false)) p0 bfB 16) (memB [248])
      ((ρq q0).set ⟨.int .b32 false, ⟨2⟩⟩ (.int 31)) (memB [248]) :=
    bfload_sim accB (bfAtB' [248] true) (noVol_B _ _ _ _) rd31 rfl _
  refine ⟨hs, noRed_cmpU, (hen.1 _ _ hs).resolve_right ?_⟩
  rintro ⟨h', hr, hM⟩
  obtain ⟨rfl, -⟩ := noRedAt_rstar noRedAt_cmpU hr
  cases hM

/-! ### C6: `enter_bfincDec`'s stuck explanations

`s.a++`: the lowered `bfload` has no step at a null or short pointer,
where the volatile condition holds vacuously (no `C.BFAt`), and C's
access is undefined (`RedUB.bitField`); nor in a `volatile struct S1`,
by its `NoVolHit`, where the condition holds by `C.BFTouch` and C's
access, which has a step, is undefined (`RedUB.volBitField`). In each,
`enter_bfincDec` gives C going wrong. -/

theorem incTyA : IncTy T #[] (.signed 32) (fE 0 0 intTy) intTy .b32 .b32 true true .int .int :=
  ⟨.inl rfl, rfl, rfl, rfl, KindR.signed (w := .b32), by decide, by decide⟩

/-- C's `s.a++` through `q`. -/
abbrev incA (q : C.Ptr) : C.RExpr := bfincRedex false true (fE 0 0 intTy) (.signed 32) intTy false intTy sE 0 0 intTy q []

def ldA1 : Instr := .bfload (⟨1⟩ : Temp (.int .b32 true)) p0 bfA 16

theorem enter_incA {q : C.Ptr} {m : C.Mem} (hvol : BfLoadVolOK X.L X.act G (ρq q) m sE 0 0 (.loc q []) p0 bfA)
    (hn : ¬ ∃ ρ' mL', InstrStep G (ρq q) ldA1 m ρ' mL') : Wrongs X.L X.act (incA q) m :=
  (enter_bfincDec (L := X.L) (a := X.act) (G := G) (ρ := ρq q) (m := m) (T := T) (es := #[]) (pre := false)
    (fe := false) (ty := intTy) (x := sE) (fp := []) (n₀ := 1) (n₁ := 1) (a' := p0) (mL := m) rfl incTyA rfl accA
    ⟨_, rfl⟩ (.temp (by decide)) (Nat.le_refl _) rfl (C.Mem.MemEq.refl _) hvol).2 hn

/-- **C6.** -/
theorem enter_inc_stuck :
    Wrongs X.L X.act (incA (.addr 0)) (memB VerifiedCC.C.SemTestsBitfields.gccS1) ∧
    Wrongs X.L X.act (incA (.blk 0 8 .whole)) (memB VerifiedCC.C.SemTestsBitfields.gccS1) ∧
    (∃ r' m', C.Red X (incA q0) memVS r' m') ∧ Wrongs X.L X.act (incA q0) memVS := by
  refine ⟨enter_incA (fun q _ b o _ hq hat => ?_) ?_, enter_incA (fun q _ b o _ hq hat => ?_) ?_, ⟨_, _,
    C.Red.bfIncDec (bty := intTy) (blk := blkVS) (kl := .int) (kc := .int) (s := true) (w := 32) (r := 0) (v := -1) rfl
      bfAtVS rfl (by bf_writable) rfl rfl rfl (bfRead_ints rfl rfl (by decide)) (by decide)
      (.mk (fill := [0]) rfl (VerifiedCC.C.SemTestsBitfields.exposeFrags_ints _ _ rfl) rfl rfl) (by decide)⟩,
    enter_incA (fun q _ b o _ hq hat => ?_) ?_⟩
  · cases hq; obtain ⟨_, _, _, _, _, _, _, hr⟩ := hat; cases hr
  · rintro ⟨ρ', m', h⟩; cases h with | bfload _ _ hp hr => cases hp; cases hr
  · cases hq; obtain ⟨_, sz, _, _, _, _, hsz, hr⟩ := hat
    have e : C.compSize (X.L.comps X.act.unit) 0 = some 16 := rfl
    rw [e] at hsz; cases hsz
    cases hr with
    | blk hb _ _ hle => simp [memB, VerifiedCC.C.SemTests.mem1] at hb; subst hb; simp [blkB, blk0] at hle
  · rintro ⟨ρ', m', h⟩
    cases h with
    | bfload _ _ hp hr =>
      cases hp; cases hr with
      | blk hb _ _ hle => simp [memB, VerifiedCC.C.SemTests.mem1] at hb; subst hb; simp [blkB, blk0] at hle
  · cases hq; obtain ⟨_, _, _, _, _, _, _, hr⟩ := hat; obtain ⟨rfl, rfl⟩ := resolve0 hr
    exact .inr ⟨blkVS, rfl, touchVS⟩
  · rintro ⟨ρ', m', h⟩
    cases h with
    | bfload _ _ hp hr hnv => cases hp; obtain ⟨rfl, rfl⟩ := resolve0 hr; exact volHitVS hnv

/-! ### C1: `bfRead_placed`, a placement-dependent read

`SemTestsR3.fragMem`: the `int` block 0's byte 0 is the low byte of a
pointer to block 1, not yet placed; its other bytes `ff ff 7f`. A
32-bit signed field over block 0's four bytes reads, once block 1 is
placed at `0x7ffffffc` (one placement among others, revealed by the
read), `0x7ffffffc`, `INT_MAX - 3`, so that adding 4 overflows there (as at
every placement whose low byte is `0xfc`, the block's bytes giving the
rest), and not at placements with another low byte. With the read's addresses fixed in advance
(`fillAddr`), every read gives that value and memory (`bfRead_placed`). -/

section Placed
open VerifiedCC.C.SemTestsR3 (fragMem fragBlk tgtBlk fragMem_placement)
open VerifiedCC.Proof.CStep (fillAddr)

def bf32 : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 0, width := 32, «signed» := true }

/-- `fragMem` once the read placed and exposed block 1. -/
def mP : C.Mem :=
  (fragMem.update 1 { tgtBlk with addr := some 0x7FFFFFFC }).update 1 { tgtBlk with addr := some 0x7FFFFFFC, exposed := true }

theorem expose_P : C.Mem.ExposeFrags fragMem (C.Mem.bfBytes fragBlk bf32 0) mP := by
  show C.Mem.ExposeFrags fragMem [.frag (.blk 1 0 .whole) 0, .int 0xFF, .int 0xFF, .int 0x7F] mP
  refine .fragLive ⟨tgtBlk, rfl, rfl⟩ (.blk rfl (Nat.zero_le _) (.mk (.fresh (blk := tgtBlk) (a := 0x7FFFFFFC)
    (by simp [fragMem]) rfl rfl ⟨by decide, by decide, by decide, fun b' blk' a' hne hb _ _ => ?_, _, fragMem_placement, rfl⟩)
    rfl)) (.other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h) .nil)))
  by_cases h0 : b' = 0
  · subst h0; simp [fragMem] at hb; subst hb; simp [fragBlk, VerifiedCC.C.SemTests.blk0] at *
  · simp [fragMem, h0, hne] at hb

theorem rdP : (fragMem.commit q0 true).BFRead bf32 0 0 mP (.int 2147483644) :=
  (show C.bfVal bf32 (mP.intBytes (C.Mem.bfBytes fragBlk bf32 0)) = .int 2147483644 by decide) ▸ .mk rfl expose_P

/-- **C1.** -/
theorem placed_read :
    (∃ blk, fragMem.blocks 1 = some blk ∧ blk.addr = none) ∧
    C.Mem.RevealMore fragMem (fillAddr fragMem mP) ∧
    ∀ m₁' x', ((fillAddr fragMem mP).commit q0 true).BFRead bf32 0 0 m₁' x' → m₁' = mP ∧ x' = .int 2147483644 :=
  ⟨⟨_, rfl, rfl⟩, bfRead_placed rdP⟩

end Placed

end VerifiedCC.Proof.Lower.BfStageTests
