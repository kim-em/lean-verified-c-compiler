/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Expr

/-!
# Typed member paths (`PathTyped`, c-2a-ii settled item 26)

The roots of named lvalues and pointers (`rootL`, `rootP`), and the fact
the root-volatility lemma needs at every member access `.member e c i`
whose operand is rooted at a global with a volatile part: `namedObj`
gives `e` a structure or union type (`MemberTyped`). The trusted typing
does not give it (`Typed.lvalue`'s member case checks only `memberOk`,
#1208). Only members rooted at a used global whose declaration in the
unit has a volatile part are constrained: with a root of no volatile
part `NInv` needs no member typing, and no parameter or automatic object
has one (`Admit.objs`).

`exprMems` and its companions list the operands of the member accesses
of an expression or statement, with the traversal of `exprRefs`
(initialisers and statement expressions' bodies included).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

mutual
/-- The root variable of a named lvalue, through the nodes `namedObj`
follows: a variable, a member, a dereference of a pointer `rootP` roots. -/
def rootL : Ast.Expr → Option VarRef
  | .mk (.var r) _ _ _ => some r
  | .mk (.member e _ _) _ _ _ => rootL e
  | .mk (.deref p _) _ _ _ => rootP p
  | _ => none

/-- The root variable of a pointer expression, through the nodes
`ptrObj` follows: an array's decay, pointer arithmetic, `&*p`, `&e`, a
conversion to a pointer type other than `toBool`, a comma expression's
right operand, a `vlaBoundExpr`'s rest. It stops at a conversion to a
type that is not a pointer, so at every pointer-to-integer conversion,
and so an integer operand of an integer-to-pointer conversion has no
root (c-2a-ii settled item 17): `ptrObj` gives such a node no object
either (`ptrObj_root`). It stops at `toBool`, whose value is an integer
whatever the node's type; a typed one is not of a pointer type
(`ChainT`). -/
def rootP : Ast.Expr → Option VarRef
  | .mk (.conv .arrayDecay a _ _ _) _ _ _ => rootL a
  | .mk (.ptrAdd p _ _ _) _ _ _ => rootP p
  | .mk (.addrOf (.mk (.deref p _) _ _ _)) _ _ _ => rootP p
  | .mk (.addrOf e) _ _ _ => rootL e
  | .mk (.conv k p _ _ _) ty _ _ => if isPtrTy ty && k != .toBool then rootP p else none
  | .mk (.comma _ b) _ _ _ => rootP b
  | .mk (.vlaBoundExpr _ _ b) _ _ _ => rootP b
  | _ => none
end


mutual
/-- The operands of the member accesses of an expression. -/
def exprMems : Ast.Expr → List Ast.Expr
  | .mk n _ _ _ => nodeMems n

def nodeMems : ExprNode → List Ast.Expr
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ => []
  | .labelAddr .. => []
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => exprMems e
  | .member e _ _ => e :: exprMems e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
      exprMems a ++ exprMems b
  | .cond a b c | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .atomicCompareExchange a b c _ _ _ _ _
  | .vmPtrCompoundAssign a b c _ =>
      exprMems a ++ exprMems b ++ exprMems c
  | .call f args _ _ => exprMems f ++ exprArrMems args
  | .builtin _ args _ _ => exprArrMems args
  | .compoundLit _ steps => stepArrMems steps
  | .stmtExpr _ body v => stmtArrMems body ++ optMems v

def exprArrMems : Array Ast.Expr → List Ast.Expr
  | ⟨es⟩ => exprListMems es

def exprListMems : List Ast.Expr → List Ast.Expr
  | [] => []
  | e :: es => exprMems e ++ exprListMems es

def optMems : Option Ast.Expr → List Ast.Expr
  | none => []
  | some e => exprMems e

def stepArrMems : Array InitStep → List Ast.Expr
  | ⟨st⟩ => stepListMems st

def stepListMems : List InitStep → List Ast.Expr
  | [] => []
  | .store _ e :: st => exprMems e ++ stepListMems st
  | _ :: st => stepListMems st

def stmtMems : Stmt → List Ast.Expr
  | .expr e => exprMems e
  | .init _ steps => stepArrMems steps
  | .block _ body => stmtArrMems body
  | .ite c t e => exprMems c ++ stmtMems t ++ stmtMems e
  | .while c b | .switch c b => exprMems c ++ stmtMems b
  | .doWhile b c => stmtMems b ++ exprMems c
  | .for c st b _ => optMems c ++ optMems st ++ stmtMems b
  | .case _ _ b | .default b | .label _ b => stmtMems b
  | .ret e => optMems e
  | .vlaBound _ e | .vlaAlloc _ e _ => exprMems e
  | .vlaExit _ j => stmtMems j
  | .asm _ outs ins => exprArrMems outs ++ exprArrMems ins
  | .computedGoto e => exprMems e
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => []

def stmtArrMems : Array Stmt → List Ast.Expr
  | ⟨ss⟩ => stmtListMems ss

def stmtListMems : List Stmt → List Ast.Expr
  | [] => []
  | st :: ss => stmtMems st ++ stmtListMems ss
end

/-- **A member access's operand is typed when its root is volatile**: for
`e` rooted at a global `s` that unit `u` uses, whose declaration there
(the one `namedObj` reads) has a volatile part, every object `namedObj`
finds for `e` in an activation of `u` is of a structure or union type. -/
def MemberTyped (L : C.Linked) (u : Nat) (e : Ast.Expr) : Prop :=
  ∀ s o P g, rootL e = some (.global s o) → L.units[u]? = some P → (usedSyms P).contains s = true →
    P.globals.toList.find? (·.symbol == s) = some g → hasVolatile g.type = true →
    ∀ a : C.Act, a.unit = u → ∀ ob, namedObj ⟨L, a⟩ e = some ob → ∃ c, ob.1.ty = .composite c

end VerifiedCC.Proof.Lower
