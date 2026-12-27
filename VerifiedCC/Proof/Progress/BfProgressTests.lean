/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Expr
import VerifiedCC.C.SemTestsBitfields
import VerifiedCC.C.SemTestsCompoundCall

/-!
# Tests of the bit-field designators of the progress invariant (BF-4b-ii-b)

At `bf := true` the expression invariant (`GEAt`, `GRAt`) admits a
bit-field designator `s.b` as an operand only as the first operand of its
access (`BfKids`: a load, an assignment, a compound assignment or a
`++`/`--`), and never as a sequenced operand (`BfSeq`, `GRAt.seqd`); the
whole expression may itself be one (`expr_step` excludes it by its own
premise). At `bf := false` (`GE`, `GR`) there is none at all.

A designator unfolds (`Red.unfold`) and its operand's pending store lifts
through it (`Red.pendLift`), keeping the invariant (`red_GR`, `plug_GR`,
`plugRet_GR`). Once its operand is evaluated (`BfSettled`) and its
access's other operands are, the access is a `BFRedex` (`bfRedex_of`),
which steps or is undefined (`bf_step`: `Step.exprStep`, or
`Step.exprUBSome` with `RedUB.bitField`).

The fixtures are those of `VerifiedCC.C.SemTestsBitfields`: `s` is a
`struct S1` whose field 0 is `int a:3` and field 1 is `unsigned b:5`.
-/

namespace VerifiedCC.Proof.Progress.BfProgressTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests (T intTy)
open VerifiedCC.C.SemTestsBitfields (X sE fE bfL ex memB gccS1 bfA uintTy dblTy volIntTy s1Ty bfFC
  bf_load_value bf_null_ub bf_fcompound_inSlice)
open VerifiedCC.C.SemTestsCompoundCall (noConflict_le1)

/-! ### Fixtures -/

/-- An activation of `X`'s unit with `s` bound to block 0 and `x` to
block 1. -/
def aS : Act := { X.act with locals := fun x => if x = "s" then some 0 else if x = "x" then some 1 else none }

/-- The load `s.a` (lvalue conversion). -/
def ld : ExprNode := .conv .lvalue (fE 0 0 intTy) false false []

/-- `s.a`'s designator with `s` evaluated to `p`. -/
def dsa (p : Ptr) : RExpr := bfL 0 0 intTy p

/-- The constant `5`. -/
def five : Ast.Expr := .mk (.intConst 5) intTy .rvalue default
/-- `s.a = 5`. -/
def asg : ExprNode := .assign (fE 0 0 intTy) five

/-- `s.b += 1`, of integer computation type. -/
def cmpI : ExprNode := .compoundAssign .add (.signed 32) (fE 0 1 uintTy) (ex (.intConst 1) intTy) intTy .usualArith .assign false

/-- `s.a++`. -/
def inc : ExprNode := .incDec false true (fE 0 0 intTy) (.signed 32) intTy false

theorem intTy_bfDOK : BfDOK intTy := ⟨rfl, _, rfl⟩
theorem uintTy_bfDOK : BfDOK uintTy := ⟨rfl, _, rfl⟩

theorem dsa_settled (p : Ptr) : BfSettled (dsa p) := ⟨_, _, _, _, _, _, rfl⟩

/-- `X`'s link has no function. -/
theorem noFun (u : Nat) (sym : String) : X.L.funDefIn u sym = none := by
  unfold Linked.funDefIn; cases u <;> rfl

theorem ld_nodeOK : NodeOK X.L.target (X.L.comps aS.unit) (X.L.enums aS.unit) ld intTy := .inl ⟨rfl, rfl⟩

/-- The load of `s.a` with any operand admitted at `bf := true`. -/
theorem gr_ld {k : RExpr} (hk : GRAt X.L aS true k) : GRAt X.L aS true (.op ld intTy [k]) :=
  .op ld_nodeOK (by simp [ld, seqRest]) (by simpa using hk) (by simp [ld]) (fun hv => absurd hv.1 (by decide))
    (hat := fun h => by simp [AtomOK, ld] at h) (hvm := fun _ h => by simp [vmStride, ld] at h)
    (hho := fun h => by simp [compoundLhs, ld] at h)
    (hbk := fun _ => ⟨⟨fun _ => ⟨trivial, trivial⟩, by simp⟩, by simp [BfSeq, ld, seqRest]⟩)

/-- `s.a` itself, at `bf := true`. -/
theorem ge_sa : GEAt X.L aS true (fE 0 0 intTy) :=
  .bitField rfl intTy_bfDOK .var (.localVar (by simp [aS]))

/-! ### A load of `s.a`, from source to its access -/

/-- Stage 0: `s.a` unevaluated, the operand of its load. -/
def e0 : RExpr := .op ld intTy [.src (fE 0 0 intTy)]
/-- Stage 1: `s.a` unfolded (`Red.unfold`), `s` unevaluated. -/
def e1 : RExpr := .op ld intTy [.op (.bitField sE 0 0) intTy [.src sE]]
/-- Stage 2: `s` evaluated (`Red.localVar`), the designator settled. -/
def e2 : RExpr := .op ld intTy [dsa (.blk 0 0 .whole)]

theorem e0_gr : GRAt X.L aS true e0 := gr_ld (.src ge_sa)

/-- The unfolding, plugged back into the load, keeps the invariant. -/
theorem e1_gr : GRAt X.L aS true e1 := by
  have hp : Plug e0 (.src (fE 0 0 intTy)) (.op (.bitField sE 0 0) intTy [.src sE]) e1 := .kid (i := 0) rfl .here
  obtain ⟨hr, h⟩ := plug_GR hp e0_gr
  exact h (red_GR (m := memB gccS1) (m' := memB gccS1) (.unfold (es := [sE]) rfl) hr)
    (fun h => by cases h with | src h => cases h) (fun _ => trivial) rfl (.inl rfl) (fun _ _ => trivial)

/-- The evaluation of `s` (`red_sE`), plugged into the designator, keeps
the invariant. -/
theorem e2_gr : GRAt X.L aS true e2 := by
  have hp : Plug e1 (.src sE) (.loc (.blk 0 0 .whole) []) e2 := .kid (i := 0) rfl (.kid (i := 0) rfl .here)
  obtain ⟨hr, h⟩ := plug_GR hp e1_gr
  exact h .loc (fun _ => .loc) (fun h => by simp [NotLv, sE, ex] at h) rfl (.inl rfl) (fun _ h => (h : False).elim)

/-- `s` evaluates to its block. -/
theorem red_sE {m : Mem} : Red ⟨X.L, aS⟩ (.src sE) m (.loc (.blk 0 0 .whole) []) m := .localVar rfl

/-- At each stage a position can go on (`decomp`)... -/
theorem e_decomp (m : Mem) :
    (∃ r, (∀ r', ∃ e', Plug e0 r r' e') ∧ Next X.L aS m r) ∧
    (∃ r, (∀ r', ∃ e', Plug e1 r r' e') ∧ Next X.L aS m r) ∧
    (∃ r, (∀ r', ∃ e', Plug e2 r r' e') ∧ Next X.L aS m r) :=
  ⟨decomp m e0_gr rfl rfl (e0_gr.not_settled_of fun _ h => h),
   decomp m e1_gr rfl rfl (e1_gr.not_settled_of fun _ h => h),
   decomp m e2_gr rfl rfl (e2_gr.not_settled_of fun _ h => h)⟩

/-- ...and the expression steps (`expr_step`). -/
theorem e_step (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) (m : Mem) :
    (∃ l s', Step X.L E log (.expr e0 c k aS stk m) l s') ∧
    (∃ l s', Step X.L E log (.expr e1 c k aS stk m) l s') ∧
    (∃ l s', Step X.L E log (.expr e2 c k aS stk m) l s') := by
  have hR : ∀ {u sym d body}, X.L.funDefIn u sym = some (d, body) → d.type.variadic = true →
      ∀ c, d.type.ret.ty.nonAtomic ≠ .composite c := by intro _ _ _ _ h; simp [noFun] at h
  have hF : ∀ {u sym d body}, X.L.funDefIn u sym = some (d, body) → d.type.variadic = true →
      (vaFixed X.L.target 0 vaGpEnd 0 (body.params.toList.map (vaTy (X.L.enums u) ·.incoming.ty.nonAtomic))).isSome = true := by
    intro _ _ _ _ h; simp [noFun] at h
  have hN : ∀ {u sym d body}, X.L.funDefIn u sym = some (d, body) → d.type.variadic = true →
      d.type.prototyped = true ∧ body.params.size = d.type.params.length := by intro _ _ _ _ h; simp [noFun] at h
  have hP : ParamsNotComp X.L := by intro _ _ _ _ h; simp [noFun] at h
  have hPE : ParamsNotEnum X.L := by intro _ _ _ _ h; simp [noFun] at h
  have hPA : ParamsNotAtomicCplx X.L := by intro _ _ _ _ h; simp [noFun] at h
  exact ⟨expr_step E hR hF hN rfl hP hPE hPA e0_gr rfl rfl (fun _ h => h),
    expr_step E hR hF hN rfl hP hPE hPA e1_gr rfl rfl (fun _ h => h),
    expr_step E hR hF hN rfl hP hPE hPA e2_gr rfl rfl (fun _ h => h)⟩

/-- Stage 2, the load with its designator settled, is a `BFRedex`. -/
theorem e2_bfRedex : BFRedex X.L.target (X.L.enums aS.unit) e2 :=
  bfRedex_of (n := ld) trivial trivial intTy_bfDOK (by simp)

/-! ### Its outcomes -/

/-- A live field gives its value and its own bits as the footprint
(`Red.bfLoad`, `g1.a` of `SemTestsBitfields` reads −1). -/
theorem ld_live (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step X.L E log (.expr (.op ld intTy [dsa (.blk 0 0 .whole)]) c k X.act stk (memB gccS1)) none
      (.expr (.val (.int (-1)) (bfFoot bfA false 0 0)) c k X.act stk (memB gccS1)) :=
  .exprStep (noConflict_le1 _ (by decide)) (PlugRed.of_plug rfl .here) bf_load_value

/-- A null designator goes wrong (`RedUB.bitField`). -/
theorem ld_null (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) (m : Mem) :
    Step X.L E log (.expr (.op ld intTy [dsa (.addr 0)]) c k X.act stk m) none .wrong :=
  .exprUBSome (r' := .val .void []) .here (bf_null_ub m)

/-! ### The other accesses -/

/-- `s.a = 5` with its right operand evaluated is a `BFRedex`... -/
theorem asg_bfRedex (p : Ptr) : BFRedex T #[] (.op asg intTy [dsa p, .val (.int 5) []]) :=
  bfRedex_of (n := asg) trivial (show NotLv (.val (.int 5) []) from trivial) intTy_bfDOK (by simp [RExpr.done])

/-- ...unfinished, it is admitted (`BfKids`) but no `BFRedex`, and its
right operand is the position that goes on (`Red.intConst`). -/
theorem asg_unfinished (p : Ptr) (m : Mem) :
    BfKids T #[] asg [dsa p, .src five] ∧ ¬ BFRedex T #[] (.op asg intTy [dsa p, .src five]) ∧
      Plug (.op asg intTy [dsa p, .src five]) (.src five) (.val (.int 5) []) (.op asg intTy [dsa p, .val (.int 5) []]) ∧
      Red X (.src five) m (.val (.int 5) []) m :=
  ⟨⟨fun _ => ⟨trivial, show NotLv (.src five) from trivial⟩, by simp [five]; exact fun h => h⟩,
   (fun h => by cases h), Plug.kid (i := 1) rfl .here, Red.intConst⟩

/-- `s.b += 1` (integer), `s.b += 1.0` (floating, `FltCompoundInSlice`)
and `s.a++` are `BFRedex`es. -/
theorem cmpI_bfRedex (p : Ptr) : BFRedex T #[] (.op cmpI intTy [bfL 0 1 uintTy p, .val (.int 1) []]) :=
  bfRedex_of (n := cmpI) (.inl ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩) (show NotLv (.val (.int 1) []) from trivial)
    uintTy_bfDOK (by simp [RExpr.done])

theorem cmpF_bfRedex (p : Ptr) (v : Val) : BFRedex T #[] (.op bfFC dblTy [bfL 0 1 uintTy p, .val v []]) :=
  bfRedex_of (n := bfFC) (.inr bf_fcompound_inSlice) (show NotLv (.val v []) from trivial)
    uintTy_bfDOK (by simp [RExpr.done])

theorem inc_bfRedex (p : Ptr) : BFRedex T #[] (.op inc intTy [dsa p]) :=
  bfRedex_of (n := inc) ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ trivial intTy_bfDOK (by simp)

/-! ### A returning call under the designator: `get_s()->b` -/

def sPtrQ : QualType := .mk (.pointer s1Ty) {} none
/-- `get_s`'s type: `struct S1 *(void)`. -/
def gsTy : FunType := .mk sPtrQ [] false true
def gsFnQ : QualType := .mk (.function gsTy) {} none
def gsFn : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "get_s" none)) gsFnQ .lvalue default) false false [])
    (.mk (.pointer gsFnQ) {} none) .rvalue default
def callN : ExprNode := .call gsFn #[] gsTy false
def callE : Ast.Expr := .mk callN sPtrQ .rvalue default
/-- `*get_s()` and `get_s()->b`. -/
def derefE : Ast.Expr := .mk (.deref callE false) s1Ty .lvalue default
def ldB : ExprNode := .conv .lvalue (ex (.bitField derefE 0 1) uintTy) false false []

/-- The load of `get_s()->b` with the call ready (its callee evaluated)... -/
def eCall (q : Ptr) : RExpr :=
  .op ldB uintTy [.op (.bitField derefE 0 1) uintTy [.op (.deref callE false) s1Ty [.op callN sPtrQ [.val (.ptr q) []]]]]
/-- ...and with its value returned (`PlugRet`). -/
def eRet (p : Ptr) : RExpr :=
  .op ldB uintTy [.op (.bitField derefE 0 1) uintTy [.op (.deref callE false) s1Ty [.val (.ptr p) []]]]

theorem gr_call (q : Ptr) : GRAt X.L aS true (.op callN sPtrQ [.val (.ptr q) []]) :=
  .op (.inr (.inl ⟨gsFn, #[], gsTy, false, rfl, by simp, by simp, rfl, .inl (fun _ h => by cases h), by simp⟩))
    (by simp [callN, seqRest]) (fun k hk => by simp at hk; subst hk; exact .val) (by simp [callN])
    (fun hv => by simp [VolOK, callN] at hv)
    (hat := fun h => by simp [AtomOK, callN] at h) (hvm := fun _ h => by simp [vmStride, callN] at h)
    (hho := fun h => by simp [compoundLhs, callN] at h)
    (hbk := fun _ => ⟨BfKids.of_none (by simp [not_bfd_val]), by simp [BfSeq, callN, seqRest]⟩)

theorem gr_deref {k : RExpr} (hk : GRAt X.L aS true k) (hb : ¬ IsBfD k) :
    GRAt X.L aS true (.op (.deref callE false) s1Ty [k]) :=
  .op (.inl trivial) (by simp [seqRest]) (by simpa using hk) (by simp) (fun hv => by simp [VolOK] at hv)
    (hat := fun h => by simp [AtomOK] at h) (hvm := fun _ h => by simp [vmStride] at h)
    (hho := fun h => by simp [compoundLhs] at h)
    (hbk := fun _ => ⟨BfKids.of_none (by simpa using hb), by simp [BfSeq, seqRest]⟩)

theorem gr_ldB {k : RExpr} (hk : GRAt X.L aS true k) : GRAt X.L aS true (.op ldB uintTy [k]) :=
  .op (.inl ⟨rfl, rfl⟩) (by simp [ldB, seqRest]) (by simpa using hk) (by simp [ldB]) (fun hv => absurd hv.1 (by decide))
    (hat := fun h => by simp [AtomOK, ldB] at h) (hvm := fun _ h => by simp [vmStride, ldB] at h)
    (hho := fun h => by simp [compoundLhs, ldB] at h)
    (hbk := fun _ => ⟨⟨fun _ => ⟨trivial, trivial⟩, by simp⟩, by simp [BfSeq, ldB, seqRest]⟩)

theorem eCall_gr (q : Ptr) : GRAt X.L aS true (eCall q) :=
  gr_ldB (.bfd rfl uintTy_bfDOK .deref (gr_deref (gr_call q) (fun h => h)))

/-- The returned value, plugged under the designator, keeps the
invariant (`plugRet_GR`, through `GRAt.bfd`). -/
theorem eRet_gr (q p : Ptr) : GRAt X.L aS true (eRet p) := by
  have hp : PlugRet (eCall q) (.op callN sPtrQ [.val (.ptr q) []]) (.val (.ptr p) []) (eRet p) :=
    .kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here))
  obtain ⟨-, h⟩ := plugRet_GR hp (eCall_gr q)
  exact h .val (fun h => by cases h) (fun _ => trivial) rfl (.inl rfl) (fun _ h => (h : False).elim)

/-! ### Pending stores -/

/-- A pending store of the designator's operand lifts through it
(`Red.pendLift`)... -/
theorem dsa_pendLift {m : Mem} (st) (p : Ptr) : GRAt X.L aS true (.pend st (dsa p)) :=
  red_GR (m := m) (m' := m) (.pendLift (i := 0) rfl rfl) (.bfd rfl intTy_bfDOK (.pend .loc) (.pend .loc))

/-- ...and then through its access, keeping the invariant. -/
theorem ld_pendLift {m : Mem} (st) (p : Ptr) : GRAt X.L aS true (.pend st (.op ld intTy [dsa p])) :=
  red_GR (m := m) (m' := m) (.pendLift (i := 0) rfl rfl) (gr_ld (.pend (.bfd rfl intTy_bfDOK .loc .loc)))

/-- A designator under a pending store is still one: not admitted as an
assignment's right operand. -/
theorem not_asg_right_pend (st) (p q : Ptr) : ¬ BfKids T #[] asg [.loc q [], .pend st (dsa p)] :=
  fun h => h.2 (.pend st (dsa p)) (by simp) (show IsBfD (dsa p) from trivial)

/-! ### Not admitted elsewhere -/

/-- Not as the operand of a node that is no access (`BfAcc`): `!s.a`. Its
runtime shape is the designator of `s.a`, unfolded and settled, as the
operand of `!`. -/
theorem not_logNot (p : Ptr) {L : Linked} {a : Act} :
    ¬ GRAt L a true (.op (.logNot (fE 0 0 intTy)) intTy [dsa p]) := by
  intro h
  cases h with
  | op _ _ _ _ _ _ _ _ hbk => exact absurd ((hbk rfl).1.1 trivial).1 (by simp [BfAcc])

/-- Not as an assignment's right operand. -/
theorem not_asg_right (p q : Ptr) : ¬ BfKids T #[] asg [.loc q [], dsa p] :=
  fun h => h.2 (dsa p) (by simp) trivial

/-- An access whose other operand is a designator (`s.a = t`, `t` a
location): its shape (`BfShape`) asks for an operand that is none. -/
theorem not_asg_loc (p q : Ptr) : ¬ BfKids T #[] asg [dsa p, .loc q []] :=
  fun h => (h.1 trivial).2

/-- A compound assignment with an extra operand. -/
theorem not_cmp_extra (p : Ptr) :
    ¬ BfKids T #[] cmpI [bfL 0 1 uintTy p, .val (.int 1) [], .val (.int 1) []] :=
  fun h => (h.1 trivial).2

/-- A volatile field (`BfDOK`). -/
theorem not_volatile (p : Ptr) {L : Linked} {a : Act} :
    ¬ GRAt L a true (.op (.bitField sE 0 0) volIntTy [.loc p []]) := by
  intro h
  cases h with
  | op hn => exact not_nodeOK_bitField hn
  | bfd _ hd => exact absurd hd.1 (by decide)

/-- Not as a sequenced operand. -/
theorem not_seqd (p : Ptr) {L : Linked} {a : Act} {n ty fp} : ¬ GRAt L a true (.seqd n ty fp (dsa p)) := by
  intro h
  cases h with
  | seqd _ _ hbs => exact hbs rfl trivial

/-- `0, s.a`: the comma's right operand is a sequenced source operand
(`BfSeq`), not admitted as a raw designator... -/
def zero : Ast.Expr := ex (.intConst 0) intTy
def commaRaw : Ast.Expr := .mk (.comma zero (fE 0 0 intTy)) intTy .rvalue default

theorem not_comma_raw {L : Linked} {a : Act} : ¬ GEAt L a true commaRaw := by
  intro h
  cases h with
  | node _ _ _ _ _ _ _ hbk => exact (hbk rfl).2 (fE 0 0 intTy) (by simp [seqRest]) trivial
  | vm hk => simp [vmKids] at hk

/-- ...but as the operand of its load it is (`0, (int)s.a`), and the
comma's step to its right operand (`Red.commaL`) keeps the invariant. -/
def ldE : Ast.Expr := .mk ld intTy .rvalue default
def commaLd : ExprNode := .comma zero ldE

theorem ge_ldE : GEAt X.L aS true ldE :=
  .node rfl ld_nodeOK (by simpa using ge_sa) (by simp [ld, seqRest]) (fun hv => absurd hv.1 (by decide))
    (fun h => by simp [AtomOK, ld] at h) (fun _ h => by simp [vmStride, ld] at h)
    (fun _ => ⟨⟨fun _ => ⟨trivial, trivial⟩, by simp⟩, by simp [BfSeq, ld, seqRest]⟩)

theorem commaL_gr {m : Mem} :
    GRAt X.L aS true (.seqd commaLd intTy (Footprint.settle []) (.src ldE)) :=
  red_GR (m := m) (m' := m) (r := .op commaLd intTy [.val (.int 0) []]) (.commaL rfl)
    (.op (.inl trivial) (by simpa [commaLd, seqRest] using ge_ldE)
      (fun k hk => by simp at hk; subst hk; exact .val) (by simp [commaLd])
      (fun hv => by simp [VolOK, commaLd] at hv)
      (hat := fun h => by simp [AtomOK, commaLd] at h) (hvm := fun _ h => by simp [vmStride, commaLd] at h)
      (hho := fun h => by simp [compoundLhs, commaLd] at h)
      (hbk := fun _ => ⟨⟨fun h => (h : False).elim, by simp⟩,
        by simp [BfSeq, commaLd, seqRest]; exact fun h => h⟩))

/-! ### A held read: `x += s.a` -/

def xE : Ast.Expr := ex (.var (.local "x")) intTy
def cmpX : ExprNode := .compoundAssign .add (.signed 32) xE ldE intTy .usualArith .assign false

/-- `x += s.a` with `x`'s read made and held, its right operand the load
of `s.a` with the designator settled. -/
def held (p : Ptr) (bs : List AByte) : RExpr :=
  .op cmpX intTy [.loc (.blk 1 0 .whole) [], .op ld intTy [dsa p], .val (.agg bs) []]

theorem held_gr (p : Ptr) (bs : List AByte) : GRAt X.L aS true (held p bs) :=
  .op (.inl ⟨rfl, rfl, .inl ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩) (by simp [cmpX, seqRest])
    (fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · exact .loc
      · exact gr_ld (.bfd rfl intTy_bfDOK .loc .loc)
      · exact .val)
    (by simp [cmpX]) (fun hv => by simp [VolOK, cmpX] at hv)
    (hat := fun h => by simp [AtomOK, cmpX] at h) (hvm := fun _ h => by simp [vmStride, cmpX] at h)
    (hho := fun _ => .inr (.inl ⟨_, _, _, _, rfl, rfl⟩))
    (hbk := fun _ => ⟨⟨fun h => (h : False).elim, by simp [IsBfD, ld]⟩, by simp [BfSeq, cmpX, seqRest]⟩)

/-- The read-modify-write in progress goes on (`rmw_next`), and the
expression steps (`rmw_step`): its right operand's access is a
`BFRedex`. -/
theorem held_step (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) (m : Mem)
    (p : Ptr) (bs : List AByte) : ∃ l s', Step X.L E log (.expr (held p bs) c k aS stk m) l s' :=
  rmw_step (noConflict_le1 _ (by simp [held, dsa, bfL, RExpr.touched, touchedList])) (held_gr p bs) rfl rfl

/-- At `bf := false`, no designator at all. -/
theorem not_false (p : Ptr) {L : Linked} {a : Act} : ¬ GR L a (dsa p) := by
  intro h
  cases h with
  | op hn => exact not_nodeOK_bitField hn
  | bfd h => cases h

theorem not_false_src {L : Linked} {a : Act} : ¬ GE L a (fE 0 0 intTy) := by
  intro h
  cases h with
  | node hk hn => exact not_nodeOK_bitField hn
  | bitField h => cases h
  | vm hk => simp [vmKids] at hk

end VerifiedCC.Proof.Progress.BfProgressTests
