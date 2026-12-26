/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Code
import VerifiedCC.Proof.Lower.BfNbAttr

/-!
# The typing of the bit-field accesses

docs/design/BITFIELDS.md, PRs BF-4a and BF-4b-i: the lowering emits the
bit-field accesses (`LowRAt.bfload`, `bfassign`, `bfcompound`,
`bfincDec`). `Typed` types a bit-field designator only at its `bf` flag
(BF-3, `Typed.bfLvalue`): at `bf := false` the load, assignment,
compound assignment and `++`/`--` ask `Typed.lvalue` of their
designator, which a bit-field designator never is (it has no address),
so a proof at `bf := false` dismisses these cases (`typed_bf`,
`bf_untyped`). Since BF-4b-i the leaf consumers of `LowRAt` take the
typing at any `bf` and prove the four cases at `bf := true`
(`bfLvalue_spec`, `bf_typed`); their other cases read the accesses'
typing off a bit-field designator as at `bf := false` (the simp set
`bf_nb`, `LowLAt.not_bf`). Since BF-4b-ii the decomposition
(`ExprDecomp.LowRAt.decomp`, `MRAt.decomp`) holds at any `bf` too, the
four accesses its heads (`OwnAt.bfload` ..); since BF-4b-ii-b-2 it takes
the expression invariant at the same `bf` (`GRAt`), so those cases are
reached at `bf := true`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Compile.Lower

/-- The nodes of the bit-field accesses: a load, an assignment, a
compound assignment or `++`/`--` whose designator is a bit-field's
(`isBfDesig`). -/
def BfNode : ExprNode → Prop
  | .conv .lvalue e _ _ _ | .assign e _ | .compoundAssign _ _ e _ _ _ _ _ | .incDec _ _ e _ _ _ => isBfDesig e = true
  | _ => False

/-- A bit-field designator is no `Typed.lvalue`, at every flag. -/
theorem typed_lvalue_bf {Y : Typed.Ctx} {e : Ast.Expr} {fl vl vo atom bf : Bool} (h : isBfDesig e = true) :
    Typed.lvalue Y e fl vl vo atom bf = false := by
  obtain ⟨n, ty, c, l⟩ := e
  cases n <;> simp_all [isBfDesig, Typed.lvalue]

theorem typed_node'_bf {Y : Typed.Ctx} {ty : QualType} {n : ExprNode} {fl vl vo atom : Bool} (hn : BfNode n) :
    Typed.node' Y ty n fl vl vo atom false = false := by
  unfold BfNode at hn
  split at hn <;> first
    | (cases hn)
    | (cases fl <;> cases vl <;> simp [Typed.node', typed_lvalue_bf hn])

theorem typed_nodeF_bf {Y : Typed.Ctx} {ty : QualType} {n : ExprNode} {vl vo atom bf : Bool} (hn : BfNode n) :
    Typed.nodeF Y ty n vl vo atom bf = false := by
  unfold BfNode at hn
  split at hn <;> first
    | (cases hn)
    | (simp [Typed.nodeF, typed_lvalue_bf hn])

/-- **No typed bit-field access at `bf := false`**: the typing of an
expression whose node is a bit-field access fails there, at every other
flag. -/
theorem typed_bf {Y : Typed.Ctx} {n : ExprNode} {ty c l} {fl vl vo atom : Bool} (hn : BfNode n)
    (h : Typed.expr Y (.mk n ty c l) fl vl vo atom false = true) : False := by
  cases fl
  · simp [Typed.expr, typed_node'_bf hn] at h
  · simp only [Typed.expr] at h
    split at h
    · simp [typed_nodeF_bf hn] at h
    · simp [typed_node'_bf hn] at h

/-- Dismiss the case of a bit-field access by its typing hypothesis `h`
at `bf := false`: a `Typed.expr`, `Typed.node'` or `Typed.nodeF` fact,
or the branches of an unfolded `Typed.expr` (its `split` on the floats
flag): a pin until BF-4b. -/
macro "bf_untyped " h:ident : tactic =>
  `(tactic| (exfalso; first
    | exact typed_bf (by simp [BfNode, isBfDesig]) $h:ident
    | (rw [typed_node'_bf (by simp [BfNode, isBfDesig])] at $h:ident; cases $h:ident)
    | (rw [typed_nodeF_bf (by simp [BfNode, isBfDesig])] at $h:ident; cases $h:ident)
    | (split at $h:ident <;> first
        | (rw [typed_nodeF_bf (by simp [BfNode, isBfDesig])] at $h:ident; cases $h:ident)
        | (rw [typed_node'_bf (by simp [BfNode, isBfDesig])] at $h:ident; cases $h:ident))))

/-! ### The typing of the accesses' nodes at any `bf`, off a bit-field

At `bf := true`, the lvalue conversion, the assignment, the compound
assignment and `++`/`--` accept a bit-field designator too
(`Typed.bfLvalue`); at a designator that is no bit-field's
(`isBfDesig`), their typing is the one at `bf := false`, its operands
typed at `bf`. -/

/-- The lowering lowers no bit-field designator as an lvalue (a
bit-field has no address). -/
theorem LowLAt.not_bf {X : ECtx} {fl : Bool} {e : Ast.Expr} {n code p n'} (h : LowLAt X fl e n code p n') :
    isBfDesig e = false := by
  cases h <;> rfl

section
open Typed
open VerifiedCC.Frontend.Slice (Ty QualType.slice? QualType.flt? QualType.object? isVoidTy callType)

theorem bfLvalue_nb {X : Typed.Ctx} {e : Ast.Expr} (h : isBfDesig e = false) (fl vl vo atom : Bool) :
    Typed.bfLvalue X e fl vl vo atom = false := by
  obtain ⟨n, ty, c, l⟩ := e
  cases n <;> simp_all [isBfDesig, Typed.bfLvalue]

/-- A bit-field designator is of an integer type (`Typed.bfMemberOk`). -/
theorem bfLvalue_int {X : Typed.Ctx} {e : Ast.Expr} {fl vl vo atom : Bool} (h : Typed.bfLvalue X e fl vl vo atom = true) :
    ∃ k, e.ty.ty = .int k := by
  obtain ⟨n, ty, c, l⟩ := e
  cases n <;> simp only [Typed.bfLvalue, Bool.false_eq_true] at h
  simp only [Bool.and_eq_true, Typed.bfMemberOk] at h
  obtain ⟨-, hm⟩ := h
  split at hm <;> try (simp at hm)
  split at hm <;> try (simp at hm)
  exact ⟨_, by simpa [Ast.Expr.ty] using hm.1.1.1.1.1.1.1.1⟩

/-- A typed bit-field designator's structure designator is an lvalue
(at `bf`). -/
theorem bfLvalue_lvalue {X : Typed.Ctx} {x : Ast.Expr} {c i : Nat} {ty : QualType} {c₀ l₀} {fl vl vo atom : Bool}
    (h : Typed.bfLvalue X (.mk (.bitField x c i) ty c₀ l₀) fl vl vo atom = true) :
    Typed.lvalue X x fl vl vo atom true = true := by
  simp only [Typed.bfLvalue, Bool.and_eq_true] at h
  exact h.1.1.1.1.1

/-- The typing of a bit-field access at `bf := true` is `node'`'s
(`nodeF` types no bit-field access). -/
theorem bf_typed {Y : Typed.Ctx} {n : ExprNode} {ty c l} {fl vl vo atom : Bool} (hn : BfNode n)
    (h : Typed.expr Y (.mk n ty c l) fl vl vo atom true = true) : Typed.node' Y ty n fl vl vo atom true = true := by
  cases fl
  · exact h
  · simp only [Typed.expr] at h
    split at h
    · rw [typed_nodeF_bf hn] at h; cases h
    · exact h

/-- A typed bit-field designator: its structure's designator is an
lvalue (at `bf`), and the field's bytes are at most eight
(`Typed.bfMemberOk`). -/
theorem bfLvalue_spec {X : Typed.Ctx} {x : Ast.Expr} {c i : Nat} {ty : QualType} {c₀ l₀} {fl vl vo atom : Bool}
    (h : Typed.bfLvalue X (.mk (.bitField x c i) ty c₀ l₀) fl vl vo atom = true) {mb : Member} {bf : BitFieldLayout}
    (hm : C.memberOf X.P.composites c i = some mb) (hb : mb.bitField = some bf) :
    Typed.lvalue X x fl vl vo atom true = true ∧ C.bfCoverLen bf ≤ 8 := by
  simp only [Typed.bfLvalue, Bool.and_eq_true, Typed.bfMemberOk, hm] at h
  refine ⟨h.1.1.1.1.1, ?_⟩
  have h2 := h.2
  revert h2
  split
  · rename_i sz _
    split <;> simp_all
  · simp

/-- So no designator of a structure or union is a bit-field's. -/
theorem bfLvalue_comp {X : Typed.Ctx} {e : Ast.Expr} {k : Nat} (hk : e.ty.ty = .composite k) (fl vl vo atom : Bool) :
    Typed.bfLvalue X e fl vl vo atom = false := by
  cases h : Typed.bfLvalue X e fl vl vo atom
  · rfl
  · obtain ⟨_, h'⟩ := bfLvalue_int h; rw [hk] at h'; cases h'

@[bf_nb] theorem node'_load_nb {X : Typed.Ctx} {ty : QualType} {e : Ast.Expr} {cf fe rp} (h : isBfDesig e = false) (fl vo atom bf : Bool) :
    Typed.node' X ty (.conv .lvalue e cf fe rp) fl false vo atom bf = (lvalue X e fl false vo atom bf && isScalar X.P.enums e vo && (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == tyOf X.P.enums e vo) := by
  cases bf <;> cases vo <;> simp only [Typed.node', bfLvalue_nb h, Bool.or_false] <;> rfl

@[bf_nb] theorem node'_loadV_nb {X : Typed.Ctx} {ty : QualType} {e : Ast.Expr} {cf fe rp} (h : isBfDesig e = false) (fl vo atom bf : Bool) :
    Typed.node' X ty (.conv .lvalue e cf fe rp) fl true vo atom bf = (lvalue X e fl true vo atom bf && (vtyOf X.P.enums e).isSome && Slice.QualType.vmSlice? X.P.enums ty == vtyOf X.P.enums e) := by
  cases bf <;> cases vo <;> simp only [Typed.node', bfLvalue_nb h, Bool.or_false] <;> rfl

@[bf_nb] theorem node'_assign_nb {X : Typed.Ctx} {ty : QualType} {l r : Ast.Expr} (h : isBfDesig l = false) (fl vo atom bf : Bool) :
    Typed.node' X ty (.assign l r) fl false vo atom bf = (lvalue X l fl false vo atom bf && (isScalar X.P.enums l vo && expr X r fl false vo atom bf && tyOf X.P.enums r vo == tyOf X.P.enums l vo && (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == tyOf X.P.enums l vo || aggAssignOk X l r ty fl false vo atom bf)) := by
  cases bf <;> cases vo <;> simp only [Typed.node', bfLvalue_nb h, Bool.or_false] <;> rfl

@[bf_nb] theorem node'_assignV_nb {X : Typed.Ctx} {ty : QualType} {l r : Ast.Expr} (h : isBfDesig l = false) (fl vo atom bf : Bool) :
    Typed.node' X ty (.assign l r) fl true vo atom bf = (lvalue X l fl true vo atom bf && ((vtyOf X.P.enums l).isSome && expr X r fl true vo atom bf && vtyOf X.P.enums r == vtyOf X.P.enums l && Slice.QualType.vmSlice? X.P.enums ty == vtyOf X.P.enums l || aggAssignOk X l r ty fl true vo atom bf)) := by
  cases bf <;> cases vo <;> simp only [Typed.node', bfLvalue_nb h, Bool.or_false] <;> rfl

@[bf_nb] theorem node'_compound_nb {X : Typed.Ctx} {ty : QualType} {op k l r ct c₁ c₂ x} (h : isBfDesig l = false) (fl vl vo atom bf : Bool) :
    Typed.node' X ty (.compoundAssign op k l r ct c₁ c₂ x) fl vl vo atom bf = (arithOk k ((match vo with | false => QualType.slice? X.P.enums ct | true => Slice.QualType.sliceV? X.P.enums ct)) && lvalue X l fl vl vo atom bf && isIntTy X.P.enums l vo && !(ct.ty matches .enum _) && expr X r fl vl vo atom bf && rightOkC X.P.enums op r ct vo && qIsIntTy X.P.enums ct vo && (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == tyOf X.P.enums l vo && (compoundConv c₁ c₂ && !qIsBool X.P.enums l.ty vo) && !l.ty.quals.volatile) := by
  cases bf <;> cases vo <;> simp only [Typed.node', bfLvalue_nb h, Bool.or_false] <;> rfl

@[bf_nb] theorem node'_incDec_nb {X : Typed.Ctx} {ty : QualType} {p i l k ct x} (h : isBfDesig l = false) (fl vl vo atom bf : Bool) :
    Typed.node' X ty (.incDec p i l k ct x) fl vl vo atom bf = (arithOk k ((match vo with | false => QualType.slice? X.P.enums ct | true => Slice.QualType.sliceV? X.P.enums ct)) && lvalue X l fl vl vo atom bf && isIntTy X.P.enums l vo && qIsIntTy X.P.enums ct vo && !(ct.ty matches .enum _) && ((match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == tyOf X.P.enums l vo && !qIsBool X.P.enums l.ty vo) && !l.ty.quals.volatile) := by
  cases bf <;> cases vo <;> simp only [Typed.node', bfLvalue_nb h, Bool.or_false] <;> rfl

end

end VerifiedCC.Proof.Lower
