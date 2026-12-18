/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Ast.Program

/-!
# The automatic objects whose address a function takes

C17 6.3.2.1p2 singles out an automatic object that "could have been
declared with the `register` storage class (never had its address
taken)". The semantics marks such an object's block (`Block.regLike`), at
its allocation (`AllocLocals`), with the names this file finds: a local is
`register`-like unless its address is taken somewhere in the function, by
`&`, by an array's decay (subscripting is through the decay), of the
object or of a member at any depth (or of the object a GNU statement
expression's result designates), or as an operand of an `asm` statement
(whatever its constraint, through the lvalue conversion of a register
input). An object declared with an alignment is not `register`-like
either (C17 6.7.5p2). The search reaches every expression of the
body: compound literals' initialisers and statement expressions included.

It over-approximates the objects whose address is taken, never under: a
name it lists is not `register`-like, so its never-written character bytes
read as unspecified bytes (`Mem.LoadChar.pick`), the more defined side
(docs/design/CHOICE-ORACLE.md, section 9, the indeterminate-read fix).
-/

namespace VerifiedCC.C

open LeanCFrontend.Ast

/-- The local an lvalue designates, through member selections. -/
def Expr.baseLocalOf : Expr → Option String
  | .mk (.var (.local x)) _ _ _ => some x
  | .mk (.member e _ _) _ _ _ => Expr.baseLocalOf e
  | .mk (.bitField e _ _) _ _ _ => Expr.baseLocalOf e
  | .mk (.complexPart _ e) _ _ _ => Expr.baseLocalOf e
  | .mk (.stmtExpr _ _ (some e)) _ _ _ => Expr.baseLocalOf e
  | _ => none

/-- The local an `asm` operand designates: as `Expr.baseLocalOf`, through
the lvalue conversion the frontend wraps a register input in. -/
def Expr.asmBaseLocalOf : Expr → Option String
  | .mk (.conv .lvalue e _ _) _ _ _ => Expr.baseLocalOf e
  | e => Expr.baseLocalOf e

mutual
/-- The locals whose address the expression takes (see the module
docstring). -/
def Expr.addrTaken : Expr → List String
  | .mk n _ _ _ => ExprNode.addrTaken n
  termination_by structural x => x

def ExprNode.addrTaken : ExprNode → List String
  | .addrOf e => (Expr.baseLocalOf e).toList ++ Expr.addrTaken e
  | .conv .arrayDecay e _ _ => (Expr.baseLocalOf e).toList ++ Expr.addrTaken e
  | .conv _ e _ _ => Expr.addrTaken e
  | .vlaSizeof _ e | .unary _ _ e | .logNot e | .deref e _ | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => Expr.addrTaken e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    Expr.addrTaken a ++ Expr.addrTaken b
  | .cond c t e | .vmPtrAdd c t e _ | .vmPtrDiff c t e | .atomicCompareExchange c t e _ _ _ _ _
  | .vmPtrCompoundAssign c t e _ =>
    Expr.addrTaken c ++ Expr.addrTaken t ++ Expr.addrTaken e
  | .call f args _ => Expr.addrTaken f ++ Expr.argsAddrTaken args
  | .builtin _ args _ _ => Expr.argsAddrTaken args
  | .compoundLit _ init => InitStep.arrAddrTaken init
  | .stmtExpr _ body value => Stmt.arrAddrTaken body ++ (match value with
      | some e => Expr.addrTaken e
      | none => [])
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ => []
  termination_by structural x => x

def Expr.argsAddrTaken : Array Expr → List String
  | ⟨es⟩ => Expr.listAddrTaken es
  termination_by structural x => x

def Expr.listAddrTaken : List Expr → List String
  | [] => []
  | e :: es => Expr.addrTaken e ++ Expr.listAddrTaken es
  termination_by structural x => x

/-- An `asm` operand's object is taken as addressed, whatever its
constraint. -/
def Expr.asmAddrTaken : List Expr → List String
  | [] => []
  | e :: es => (Expr.asmBaseLocalOf e).toList ++ Expr.addrTaken e ++ Expr.asmAddrTaken es
  termination_by structural x => x

def InitStep.addrTaken : InitStep → List String
  | .store _ v => Expr.addrTaken v
  | .zero _ | .string .. => []
  termination_by structural x => x

def InitStep.arrAddrTaken : Array InitStep → List String
  | ⟨ss⟩ => InitStep.listAddrTaken ss
  termination_by structural x => x

def InitStep.listAddrTaken : List InitStep → List String
  | [] => []
  | s :: ss => InitStep.addrTaken s ++ InitStep.listAddrTaken ss
  termination_by structural x => x

/-- The locals whose address the statement takes, in its expressions,
initialisers and `asm` operands. -/
def Stmt.addrTaken : Stmt → List String
  | .expr e => Expr.addrTaken e
  | .ret (some e) => Expr.addrTaken e
  | .init _ steps => InitStep.arrAddrTaken steps
  | .block _ body => Stmt.arrAddrTaken body
  | .ite c t e => Expr.addrTaken c ++ Stmt.addrTaken t ++ Stmt.addrTaken e
  | .while c b | .doWhile b c | .switch c b => Expr.addrTaken c ++ Stmt.addrTaken b
  | .for c st b _ =>
    (match c with | some c => Expr.addrTaken c | none => []) ++
    (match st with | some st => Expr.addrTaken st | none => []) ++ Stmt.addrTaken b
  | .case _ _ b | .default b | .label _ b => Stmt.addrTaken b
  | .vlaBound _ e | .vlaAlloc _ e _ => Expr.addrTaken e
  | .vlaExit _ j => Stmt.addrTaken j
  | .asm _ outs ins => Expr.asmAddrTaken outs.toList ++ Expr.asmAddrTaken ins.toList
  | .ret none | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => []
  termination_by structural x => x

def Stmt.arrAddrTaken : Array Stmt → List String
  | ⟨ss⟩ => Stmt.listAddrTaken ss
  termination_by structural x => x

def Stmt.listAddrTaken : List Stmt → List String
  | [] => []
  | st :: ss => Stmt.addrTaken st ++ Stmt.listAddrTaken ss
  termination_by structural x => x
end

/-- Whether the automatic object `lv` of a function with body `fb` is
taken as one that could have been declared `register` (C17 6.3.2.1p2):
a named object (not a compound literal or other unnamed object) whose
address the function never takes (`Stmt.addrTaken`), declared with no
alignment (C17 6.7.5p2: a `register` declaration has none; `_Alignas(0)`,
which the frontend does not record, aside), other than a parameter. A parameter's bytes are written on entry (`BindParams`), so
whether it is `register`-like changes no read; it is taken as not, the
more defined side. -/
def regLikeIn (fb : FunctionBody) (lv : LocalVar) : Bool :=
  lv.source != "" && lv.explicitAlign.isNone && !fb.params.any (·.var.name == lv.name) && !(Stmt.addrTaken fb.body).contains lv.name

end VerifiedCC.C
