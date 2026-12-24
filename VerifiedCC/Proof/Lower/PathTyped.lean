/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.MemberRoots

/-!
# Typed member paths (`PathTyped`, c-2a-ii settled item 26)

The roots of named lvalues and pointers (`rootL`, `rootP`), and the fact
the root-volatility lemma needs at every member access `.member e c i`
whose operand is rooted at a global with a volatile part: `namedObj`
gives `e` a structure or union type (`MemberTyped`). The trusted typing
does not give it (`Typed.lvalue`'s member case checks only `memberOk`,
#1208). Among global roots, only members rooted at a used global whose
declaration in the unit has a volatile part are constrained: with a
root of no volatile part `NInv` needs no member typing. A member operand
rooted at a local of the body is constrained separately: the local's
declared type passes `C.hasVolatile = false` (`LocalMembersOK`, vacuous
today: no parameter or automatic object has a volatile part,
`Admit.objs`; the third flip needs `checkVolMembers` for locals, per
function).

`exprReads` lists the operands of the lvalue conversions, with the same
traversal; none is the entry read of a volatile parameter of the body
(`LocalNoEntryRead`, `C.EntryRead`). `C.EntryRead` recognises a shape,
which a raw AST could supply on its own; `C.volEntry`'s `paramRead`
generates it, and today's intake excludes it from function bodies (no
parameter has a volatile part, `Admit.objs`). At the third flip
`paramRead` gets an entry-only marker that the typing refuses in
source.

`exprMems` and its companions list the operands of the member accesses
of an expression or statement, with the traversal of `exprRefs`
(initialisers and statement expressions' bodies included). They and the
roots are the slice's (`VerifiedCCSpec.Frontend.MemberRoots`), whose
`checkVolMembers` refuses every member access `MemberTyped` constrains.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

export VerifiedCC.Frontend.Slice (rootL rootP exprMems nodeMems exprArrMems exprListMems optMems
  stepArrMems stepListMems stmtMems stmtArrMems stmtListMems)

/-- **A member access's operand is typed when its root is volatile**: for
`e` rooted at a global `s` that unit `u` uses, whose declaration there
(the one `namedObj` reads) has a volatile part, every object `namedObj`
finds for `e` in an activation of `u` is of a structure or union type. -/
def MemberTyped (L : C.Linked) (u : Nat) (e : Ast.Expr) : Prop :=
  ∀ s o P g, rootL e = some (.global s o) → L.units[u]? = some P → (usedSyms P).contains s = true →
    P.globals.toList.find? (·.symbol == s) = some g → hasVolatile g.type = true →
    ∀ a : C.Act, a.unit = u → ∀ ob, namedObj ⟨L, a⟩ e = some ob → ∃ c, ob.1.ty = .composite c

mutual
/-- The operands of the lvalue conversions of an expression, with the
traversal of `exprMems` (c-2a-iii-2d-2b-2): every lvalue a conversion
reads (a variable, a dereference, a member access, any other lvalue).
`LocalNoEntryRead` tests the variable shape among them. -/
def exprReads : Ast.Expr → List Ast.Expr
  | .mk n _ _ _ => nodeReads n

def nodeReads : ExprNode → List Ast.Expr
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ => []
  | .labelAddr .. => []
  | .conv k e _ _ _ => (if k = .lvalue then [e] else []) ++ exprReads e
  | .vlaSizeof _ e | .unary _ _ e | .logNot e | .deref e _ | .addrOf e
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ | .member e _ _ => exprReads e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
      exprReads a ++ exprReads b
  | .cond a b c | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .atomicCompareExchange a b c _ _ _ _ _
  | .vmPtrCompoundAssign a b c _ =>
      exprReads a ++ exprReads b ++ exprReads c
  | .call f args _ _ => exprReads f ++ exprArrReads args
  | .builtin _ args _ _ => exprArrReads args
  | .compoundLit _ steps => stepArrReads steps
  | .stmtExpr _ body v => stmtArrReads body ++ optReads v

def exprArrReads : Array Ast.Expr → List Ast.Expr
  | ⟨es⟩ => exprListReads es

def exprListReads : List Ast.Expr → List Ast.Expr
  | [] => []
  | e :: es => exprReads e ++ exprListReads es

def optReads : Option Ast.Expr → List Ast.Expr
  | none => []
  | some e => exprReads e

def stepArrReads : Array InitStep → List Ast.Expr
  | ⟨st⟩ => stepListReads st

def stepListReads : List InitStep → List Ast.Expr
  | [] => []
  | .store _ e :: st => exprReads e ++ stepListReads st
  | _ :: st => stepListReads st

def stmtReads : Stmt → List Ast.Expr
  | .expr e => exprReads e
  | .init _ steps => stepArrReads steps
  | .block _ body => stmtArrReads body
  | .ite c t e => exprReads c ++ stmtReads t ++ stmtReads e
  | .while c b | .switch c b => exprReads c ++ stmtReads b
  | .doWhile b c => stmtReads b ++ exprReads c
  | .for c st b _ => optReads c ++ optReads st ++ stmtReads b
  | .case _ _ b | .default b | .label _ b => stmtReads b
  | .ret e => optReads e
  | .vlaBound _ e | .vlaAlloc _ e _ => exprReads e
  | .vlaExit _ j => stmtReads j
  | .asm _ outs ins => exprArrReads outs ++ exprArrReads ins
  | .computedGoto e => exprReads e
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => []

def stmtArrReads : Array Stmt → List Ast.Expr
  | ⟨ss⟩ => stmtListReads ss

def stmtListReads : List Stmt → List Ast.Expr
  | [] => []
  | st :: ss => stmtReads st ++ stmtListReads ss
end

/-- **A member operand rooted at a local has a non-volatile root**
(c-2a-iii-2d-2b-2): for `e` rooted at the parameter or automatic object
`x` of the body `b`, `x`'s declared type passes `C.hasVolatile = false`
(the shallow qualifier-and-array test), so where the root's block has a
volatile bit (an `AutoVolTy` object, with `C.hasVolatile`) no such `e`
exists, and the root lemma's member typing (`MemsC`) is vacuous. Syntactic,
per body; the third flip makes it hold by `checkVolMembers` for
locals. -/
def LocalMembersOK (b : FunctionBody) (e : Ast.Expr) : Prop :=
  ∀ x, rootL e = some (.local x) → ∀ v ∈ b.params.toList.map (·.var) ++ b.locals.toList, v.name = x →
    hasVolatile v.type = false

/-- **An lvalue conversion's operand is no entry read** (c-2a-iii-2d-2b-2):
when `e`, the operand of an lvalue conversion in the source of the body
`b`, is the variable `x`, a volatile parameter of `b`, its type is not
`x`'s with `volatile` removed, so the conversion is not `C.EntryRead`
(the shape `volEntry`'s `paramRead` has). The source names a parameter
with its declared type; `Typed.lvalue`'s local case checks only that
the variable has one. iii-2d-2d adds `volEntry`'s own reads as a second
case. -/
def LocalNoEntryRead (b : FunctionBody) (e : Ast.Expr) : Prop :=
  ∀ x t c l, e = .mk (.var (.local x)) t c l → ∀ p ∈ b.params.toList, p.var.name = x →
    p.var.type.quals.volatile = true → t ≠ .mk p.var.type.ty { p.var.type.quals with volatile := false } p.var.type.written

/-- An lvalue conversion of an operand with `LocalNoEntryRead` of the
activation's body is no entry read. -/
theorem LocalNoEntryRead.not_entryRead {X : C.Ctx} {e : Ast.Expr} (h : LocalNoEntryRead X.act.body e)
    {cf fe : Bool} {rp ty kids} : ¬ C.EntryRead X (.op (.conv .lvalue e cf fe rp) ty kids) := by
  intro hE
  unfold C.EntryRead at hE
  split at hE
  · rename_i x t _ _ _ _ _ _ _ _ he
    simp only [C.RExpr.op.injEq, ExprNode.conv.injEq] at he
    obtain ⟨⟨-, rfl, -⟩, -⟩ := he
    obtain ⟨p, hp, hn, hv, ht⟩ := hE
    exact h x t _ _ rfl p hp hn hv ht
  · exact hE

end VerifiedCC.Proof.Lower
