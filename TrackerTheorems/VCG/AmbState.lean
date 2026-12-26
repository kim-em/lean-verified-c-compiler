/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbOps
import VerifiedCCSpec.Frontend.Slice

/-!
# A real state against its view

The run of a real state is simulated by its view (`Reach.sim`): the view
has the same syntax, continuations, activations and frames, its memory is
related (`MRel`), and its expression's pointers and values are related
(`ERel`: `PRel`, `AVRel`). The run stays in the fragment of the nauty leaf
functions (`sfragOK`, `rfragOK`, `NodeOK`): no calls, builtins,
floating arithmetic or comparisons, members, bit-fields, variable length
arrays, statement expressions, atomics, string initialisers, `switch`,
`goto` or `asm`, and no conversion between pointers and integers.
Conversions (`ConvOK`) may still pass through floating types, as
`(int)(double)x`; `MRel.conv` relates them (`conv_nonptr`). The fragment
is a check of shape only: which floating formats a target has, and the
rest of the slice, are `UnitsAt`'s (`Typed.checkAt`), a premise of every
theorem that runs the simulation.

The redex-level obligations (`RedSim`, `RedProg`, `RedUBSim`) are what the
statement-level simulation asks of each `Red` and `RedUB` rule of the
fragment.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The fragment -/

/-- The conversions of the fragment: none between pointers and integers,
none to a function's address, a default argument promotion or a
transparent union. -/
def ConvOK : ConvKind → Bool
  | .intPromotion | .usualArith | .lvalue | .arrayDecay | .toBool | .nullToPointer | .pointerToPointer
  | .assign | .cast | .toVoid => true
  | _ => false

/-- An integer arithmetic kind. -/
def IntArith : ArithKind → Bool
  | .signed _ | .unsigned _ => true
  | _ => false

/-- A comparison of integers or of pointers. -/
def CmpOK : CmpKind → Bool
  | .signed _ | .unsigned _ | .pointer => true
  | _ => false

/-- Not a structure or union type. -/
def NotComposite : CType → Bool
  | .composite _ => false
  | _ => true

/-- The node kinds of the fragment (its top node only); no access through
a volatile lvalue, and no load, store or cast of a structure or union. -/
def NodeOK : ExprNode → Bool
  | .var _ | .intConst _ | .sizeofType .. | .alignofType .. | .logNot _ => true
  | .conv .lvalue e _ fe _ => !fe && !e.ty.quals.volatile && NotComposite e.ty.ty
  | .conv .cast e _ fe _ => !fe && NotComposite e.ty.ty
  | .conv k _ _ fe _ => !fe && ConvOK k
  | .unary _ k _ => IntArith k
  | .arith _ k _ _ fe => !fe && IntArith k
  | .cmp _ k _ _ fe => !fe && CmpOK k
  | .ptrAdd .. | .ptrDiff .. | .logAnd .. | .logOr .. | .cond .. | .comma .. | .deref .. | .addrOf _ => true
  | .assign l _ => !l.ty.quals.volatile && NotComposite l.ty.ty
  | .ptrCompoundAssign l .. | .ptrIncDec _ _ l _ => !l.ty.quals.volatile
  | .compoundAssign _ k l _ _ tc fc _ => IntArith k && !l.ty.quals.volatile && ConvOK tc && ConvOK fc
  | .incDec _ _ l k .. => IntArith k && !l.ty.quals.volatile
  | _ => false

/-- Every node of the expression is of the fragment. -/
def ExprOK (e : Ast.Expr) : Bool := !VerifiedCC.Frontend.Slice.Expr.anyNode (fun n => !NodeOK n) e

/-- A node of the fragment whose operands are of the fragment. -/
def NodeOK' (n : ExprNode) : Bool := NodeOK n && !VerifiedCC.Frontend.Slice.ExprNode.anyKid (fun n => !NodeOK n) n

def OptOK : Option Ast.Expr → Bool
  | none => true
  | some e => ExprOK e

def InitOK : InitStep → Bool
  | .store _ e => ExprOK e
  | .zero _ => true
  | .string .. => false

mutual
/-- A statement of the fragment. -/
def sfragOK : Stmt → Bool
  | .expr e => ExprOK e
  | .init _ ⟨steps⟩ => decide (steps.length ≤ 1) && steps.all InitOK
  | .block _ body => sfragArr body
  | .ite c t e => ExprOK c && sfragOK t && sfragOK e
  | .while c b => ExprOK c && sfragOK b
  | .doWhile b c => sfragOK b && ExprOK c
  | .for c st b _ => OptOK c && OptOK st && sfragOK b
  | .ret e => OptOK e
  | .break | .continue | .null | .pragma _ => true
  | _ => false

def sfragArr : Array Stmt → Bool
  | ⟨ss⟩ => sfragList ss

def sfragList : List Stmt → Bool
  | [] => true
  | s :: ss => sfragOK s && sfragList ss
end

mutual
/-- An expression of the fragment, as far as it has been evaluated. -/
def rfragOK : RExpr → Bool
  | .src e => ExprOK e
  | .val _ _ | .loc _ _ | .hole _ => true
  | .op n _ kids => NodeOK' n && rfragList kids
  | .seqd n _ _ rest => NodeOK' n && rfragOK rest
  | .pend _ e => rfragOK e

def rfragList : List RExpr → Bool
  | [] => true
  | k :: ks => rfragOK k && rfragList ks
end

/-! ### Related expressions -/

/-- The bytes a compound assignment holds (`Red.compoundRead`), real
against the view's: one by one, and read alike as a whole pointer. -/
structure HeldRel (K : KG) (M : Mem) (bs bsv : List AByte) : Prop where
  bytes : BytesRel K M bs bsv
  whole : WholeRel K M bs bsv

theorem HeldRel.mono {K : KG} {M M' : Mem} (hk : MemKeep M M') {bs bsv : List AByte} (h : HeldRel K M bs bsv) :
    HeldRel K M' bs bsv :=
  ⟨h.bytes.mono hk, h.whole.mono hk⟩

theorem BytesRel.kext {K K' : KG} {M : Mem} (he : K.Ext M K') {bs bsv : List AByte} (h : BytesRel K M bs bsv) :
    BytesRel K' M bs bsv := by
  induction h with
  | nil => exact .nil
  | cons ho _ ih => exact .cons (ho.kext he) ih

theorem HeldRel.kext {K K' : KG} {M : Mem} (he : K.Ext M K') {bs bsv : List AByte} (h : HeldRel K M bs bsv) :
    HeldRel K' M bs bsv :=
  ⟨h.bytes.kext he, h.whole.kext he⟩

/-- A real pending store against the view's. -/
def PendRel (K : KG) (M : Mem) (st stv : PendStore) : Prop :=
  stv.blk = st.blk ∧ stv.off = st.off ∧ stv.rmw = st.rmw ∧ StoreBytes K M st.bytes stv.bytes

mutual
/-- A real expression against the view's: the same but for related
values, locations and pending stores. -/
inductive ERel (K : KG) (M : Mem) : RExpr → RExpr → Prop
  | src (e : Ast.Expr) : ERel K M (.src e) (.src e)
  | val {v vv : Val} (fp : Footprint) : AVRel K M v vv → ERel K M (.val v fp) (.val vv fp)
  | loc {p pv : Ptr} (fp : Footprint) : PRel K M p pv → ERel K M (.loc p fp) (.loc pv fp)
  /-- The bytes a compound assignment holds (`Red.compoundRead`), related
  one by one. -/
  | held {bs bsv : List AByte} (fp : Footprint) : HeldRel K M bs bsv → ERel K M (.val (.agg bs) fp) (.val (.agg bsv) fp)
  | op (n : ExprNode) (ty : QualType) {ks ksv : List RExpr} : ERels K M ks ksv → ERel K M (.op n ty ks) (.op n ty ksv)
  | seqd (n : ExprNode) (ty : QualType) (fp : Footprint) {e ev : RExpr} : ERel K M e ev →
      ERel K M (.seqd n ty fp e) (.seqd n ty fp ev)
  | hole (fp : Footprint) : ERel K M (.hole fp) (.hole fp)
  | pend {st stv : PendStore} {e ev : RExpr} : PendRel K M st stv → ERel K M e ev → ERel K M (.pend st e) (.pend stv ev)

/-- Real expressions against the view's, one by one. -/
inductive ERels (K : KG) (M : Mem) : List RExpr → List RExpr → Prop
  | nil : ERels K M [] []
  | cons {e ev es esv} : ERel K M e ev → ERels K M es esv → ERels K M (e :: es) (ev :: esv)
end

/-- Every pointer related at `K` and `M` is related at `K'` and `M'`
(a change of memory, `MemKeep`; a link; an extension of the ghost,
`KG.Ext`). -/
def PLift (K : KG) (M : Mem) (K' : KG) (M' : Mem) : Prop := ∀ p pv, PRel K M p pv → PRel K' M' p pv

/-- `M'` keeps the pointers related against `M` (`PLift` at the same
ghost). -/
abbrev PKeep (K : KG) (M M' : Mem) : Prop := PLift K M K M'

section
variable {K K' : KG} {M M' : Mem}

theorem MemKeep.pkeep (hk : MemKeep M M') : PKeep K M M' := fun _ _ h => h.mono hk

theorem PKeep.refl (K : KG) (M : Mem) : PKeep K M M := fun _ _ h => h

theorem PLift.trans {K₂ : KG} {M₂ : Mem} (h₁ : PLift K M K' M') (h₂ : PLift K' M' K₂ M₂) : PLift K M K₂ M₂ :=
  fun p pv h => h₂ p pv (h₁ p pv h)

theorem PKeep.trans {M₂ : Mem} (h₁ : PKeep K M M') (h₂ : PKeep K M' M₂) : PKeep K M M₂ :=
  PLift.trans h₁ h₂

theorem PLift.kext (he : K.Ext M K') : PLift K M K' M := fun _ _ h => h.kext he

theorem AVRel.pkeep (hk : PLift K M K' M') {v vv : Val} (h : AVRel K M v vv) : AVRel K' M' v vv := by
  rcases h with h | ⟨p, pv, h₁, h₂, hp⟩
  · exact .inl h
  · exact .inr ⟨p, pv, h₁, h₂, hk p pv hp⟩

theorem StoreBytes.pkeep (hk : PLift K M K' M') {bs bsv : List AByte} (h : StoreBytes K M bs bsv) :
    StoreBytes K' M' bs bsv := by
  rcases h with h | ⟨p, pv, hp, h₁, h₂⟩
  · exact .inl h
  · exact .inr ⟨p, pv, hk p pv hp, h₁, h₂⟩

theorem ByteRel.pkeep (hk : PLift K M K' M') {o ov : AByte} (h : ByteRel K M o ov) : ByteRel K' M' o ov := by
  rcases h with h | ⟨p, pv, k, h₁, h₂, hp⟩
  · exact .inl h
  · exact .inr ⟨p, pv, k, h₁, h₂, hk p pv hp⟩

theorem BytesRel.pkeep (hk : PLift K M K' M') {bs bsv : List AByte} (h : BytesRel K M bs bsv) :
    BytesRel K' M' bs bsv := by
  induction h with
  | nil => exact .nil
  | cons ho _ ih => exact .cons (ho.pkeep hk) ih

theorem WholeRel.plift (hk : PLift K M K' M') {bs bsv : List AByte} (h : WholeRel K M bs bsv) :
    WholeRel K' M' bs bsv := by
  rcases h with h | ⟨p, pv, h₁, h₂, hp⟩
  · exact .inl h
  · exact .inr ⟨p, pv, h₁, h₂, hk _ _ hp⟩

theorem HeldRel.pkeep (hk : PLift K M K' M') {bs bsv : List AByte} (h : HeldRel K M bs bsv) :
    HeldRel K' M' bs bsv :=
  ⟨h.bytes.pkeep hk, h.whole.plift hk⟩

theorem PendRel.pkeep (hk : PLift K M K' M') {st stv : PendStore} (h : PendRel K M st stv) : PendRel K' M' st stv :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.pkeep hk⟩

mutual
theorem ERel.pkeep (hk : PLift K M K' M') {e ev : RExpr} : ERel K M e ev → ERel K' M' e ev
  | .src e => .src e
  | .val fp hv => .val fp (hv.pkeep hk)
  | .loc fp hp => .loc fp (hk _ _ hp)
  | .held fp hs => .held fp (hs.pkeep hk)
  | .op n ty hs => .op n ty (ERels.pkeep hk hs)
  | .seqd n ty fp h => .seqd n ty fp (ERel.pkeep hk h)
  | .hole fp => .hole fp
  | .pend hs h => .pend (hs.pkeep hk) (ERel.pkeep hk h)

theorem ERels.pkeep (hk : PLift K M K' M') {es esv : List RExpr} : ERels K M es esv → ERels K' M' es esv
  | .nil => .nil
  | .cons h hs => .cons (ERel.pkeep hk h) (ERels.pkeep hk hs)
end

end

/-! ### Related states -/

/-- A real value a full expression takes against the view's: related, or
held bytes (`ERel.held`). -/
def RVRel (K : KG) (M : Mem) (v vv : Val) : Prop :=
  AVRel K M v vv ∨ ∃ bs bsv, v = .agg bs ∧ vv = .agg bsv ∧ HeldRel K M bs bsv

/-- A real state against the view's: the same syntax, continuations and
activation; related memories, expressions and returned values. The
frames may differ: the fragment never reaches them (the view is run with
no frames, `[]`, so that its return ends the derivation). -/
inductive StRel (K : KG) : State → State → Prop
  | stmt {s k a stk stkv m mv} : MRel K m mv → StRel K (.stmt s k a stk m) (.stmt s k a stkv mv)
  | expr {e ev c k a stk stkv m mv} : MRel K m mv → ERel K m e ev →
      StRel K (.expr e c k a stk m) (.expr ev c k a stkv mv)
  | ret {v vv k a stk stkv m mv} : MRel K m mv → RVRel K m v vv → StRel K (.ret v k a stk m) (.ret vv k a stkv mv)
  | wrong : StRel K .wrong .wrong
  | envWrong : StRel K .envWrong .envWrong
  | halted : StRel K .halted .halted
  | trapped : StRel K .trapped .trapped
  | refused : StRel K .refused .refused

/-- **A real configuration against its view**: related states, the same trace. -/
def SRel (K : KG) (c cv : State × List Event) : Prop := c.2 = cv.2 ∧ StRel K c.1 cv.1

/-! ### What each rule of the fragment must give -/

/-- **A real redex step, made alike in the view** (`Red`, real to view):
given a related redex of the fragment in related memories, whose view has
no undefined behaviour (`RedUB`, and a step if it is of the slice, `Step.exprUB`), the view makes a step to a related
redex in related memories, keeping every other pointer related, the
ghost extended by the identifiers the step issues. -/
def RedSim (K : KG) (X : Ctx) (r : RExpr) (M : Mem) (r' : RExpr) (M' : Mem) : Prop :=
  ∀ V rv, MRel K M V → ERel K M r rv → rfragOK r = true → ¬ RedUB X rv V →
    (RedInSlice X.L.target (X.L.enums X.act.unit) rv → ∃ rv₀ V₀, Red X rv V rv₀ V₀) →
    ∃ K' rv' V', K.Ext M K' ∧ Red X rv V rv' V' ∧ MRel K' M' V' ∧ ERel K' M' r' rv' ∧ PLift K M K' M'

/-- **A view redex step has a real one** (`Red`, view to real). -/
def RedProg (K : KG) (X : Ctx) (rv : RExpr) (V : Mem) : Prop :=
  ∀ M r, MRel K M V → ERel K M r rv → rfragOK r = true → ∃ r' M', Red X r M r' M'

/-- **A real redex undefined is undefined in the view** (`RedUB`). -/
def RedUBSim (K : KG) (X : Ctx) (r : RExpr) (M : Mem) : Prop :=
  ∀ V rv, MRel K M V → ERel K M r rv → rfragOK r = true → RedUB X rv V

end VerifiedCC.Logic.VCG
