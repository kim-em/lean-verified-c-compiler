/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Code

/-!
# The bit-field accesses are outside `Typed` at `bf := false`

docs/design/BITFIELDS.md, PR BF-4a: the lowering emits the bit-field
accesses (`LowRAt.bfload`, `bfassign`, `bfcompound`, `bfincDec`).
`Typed` types a bit-field designator only at its `bf` flag (BF-3,
`Typed.bfLvalue`), which no proof takes yet: at `bf := false` the load,
assignment, compound assignment and `++`/`--` ask `Typed.lvalue` of
their designator, which a bit-field designator never is (it has no
address). So the proofs that need the typing of the lowered expression
to cover these cases, at `bf := false`, dismiss them here (`typed_bf`,
`bf_untyped`); each such site is a pin, labelled `-- bf: generalised by
BF-4b`. The other consumers of `LowRAt` prove their facts of these
cases outright (the code's shape, its temporaries, its non-empty code).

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

theorem typed_nodeF_bf {Y : Typed.Ctx} {ty : QualType} {n : ExprNode} {vl vo atom : Bool} (hn : BfNode n) :
    Typed.nodeF Y ty n vl vo atom false = false := by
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

end VerifiedCC.Proof.Lower
