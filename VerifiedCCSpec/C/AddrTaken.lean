/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Ast.Program

/-!
# The automatic objects a function may not treat as `register`-like

C17 6.3.2.1p2 singles out an automatic object that "could have been
declared with the `register` storage class (never had its address
taken)", when it "is uninitialized (not declared with an initializer and
no assignment to it has been performed prior to use)". The semantics
marks such an object's block (`Block.regLike`), at its allocation
(`AllocLocals`), with the names this file finds: a local is
`register`-like unless the function
* takes its address somewhere, by `&`, by an array's decay (subscripting
  is through the decay), of the object or of a member at any depth (or
  of the object a GNU statement expression's result designates), or as
  an operand of an `asm` statement (whatever its constraint, through the
  lvalue conversion of a register input);
* declares it with an initialiser (`Stmt.init` with steps), reached or
  not (a jump past it, 6.8p3, leaves the value indeterminate, but the
  object was declared with an initializer);
* or assigns to it anywhere, as a whole or a member at any depth (simple
  and compound assignment, `++`, `--`), before the read or not.
An object declared with an alignment is not `register`-like either (C17
6.7.5p2). The search reaches every expression of the body: compound
literals' initialisers and statement expressions included. What the
frontend folds away or discards before the body is built the search does
not see, whatever the construct; examples reproduced are the operand of
`sizeof`, `__alignof__`, `__typeof__` and `__builtin_constant_p` (an
enumerator's included); an array bound in a type name under `sizeof`,
`_Alignof`, `_Alignas` or `__builtin_types_compatible_p`; a bound in a
prototype's parameter (a block-scope declaration or `typedef`); the
second argument of `__builtin_expect`; the pointer operand of
`__atomic_always_lock_free` and of a folded `__atomic_is_lock_free`; the
third argument of a folded `__builtin_add_overflow_p` (`_sub_`, `_mul_`);
a block-scope `_Static_assert`'s expression; a `case` label's constant
expression; an
overridden designated initialiser's expression (C17 6.7.9p19); a
`_Generic` selection's controlling expression and unselected
associations; and `_Alignas(0)`. For those the frontend's own record
decides: a local is not `register`-like either when the frontend marks it
`LocalVar.notRegisterable` (lean-c-frontend#285: the source takes its
address, by `&` or an array's decay, anywhere in its scope, evaluated or
not, or declares it with an alignment specifier, `_Alignas(0)` included).
An `asm` operand whose constraint needs memory sets no mark of its own
(an explicit `&` or decay in it does): one in a statement expression that
is not evaluated (`sizeof ({ __asm__ ("" : "=m" (c)); 0; })`) leaves no
trace, so its object is taken as `register`-like, less defined than GNU C
(docs/C-SEMANTICS.md, `c17-148`).

It over-approximates the objects C17 6.3.2.1p2 excludes, statically (an
assignment the body keeps, anywhere, excludes the object from the start),
never under (for GNU `asm`, the erased operands above, `c17-148`, are the
exception, in the less defined direction): a name it lists is not `register`-like, so its indeterminate (currently `.undef`)
character bytes read as unspecified bytes (`Mem.LoadChar.pick`), the
more defined side (docs/design/CHOICE-ORACLE.md, section 9, the
indeterminate-read fix). The names `addrTaken` keep the original reason.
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
  | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ => (Expr.baseLocalOf e).toList ++ Expr.addrTaken e
  | .vlaSizeof _ e | .unary _ _ e | .logNot e | .deref e _ | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .vaArg e
  | .atomicLoad e _ _ => Expr.addrTaken e
  | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .vmPtrIncDec _ _ a b =>
    (Expr.baseLocalOf a).toList ++ Expr.addrTaken a ++ Expr.addrTaken b
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b =>
    Expr.addrTaken a ++ Expr.addrTaken b
  | .vmPtrCompoundAssign c t e _ =>
    (Expr.baseLocalOf c).toList ++ Expr.addrTaken c ++ Expr.addrTaken t ++ Expr.addrTaken e
  | .cond c t e | .vmPtrAdd c t e _ | .vmPtrDiff c t e | .atomicCompareExchange c t e _ _ _ _ _ =>
    Expr.addrTaken c ++ Expr.addrTaken t ++ Expr.addrTaken e
  | .call f args _ _ => Expr.addrTaken f ++ Expr.argsAddrTaken args
  | .builtin _ args _ _ => Expr.argsAddrTaken args
  | .compoundLit _ init => InitStep.arrAddrTaken init
  | .stmtExpr _ body value => Stmt.arrAddrTaken body ++ (match value with
      | some e => Expr.addrTaken e
      | none => [])
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ | .labelAddr .. => []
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

/-- The locals the statement keeps from being `register`-like (see the
module docstring): whose address it takes, in its expressions,
initialisers and `asm` operands, that it declares with an initialiser, or
that it assigns to. -/
def Stmt.addrTaken : Stmt → List String
  | .expr e => Expr.addrTaken e
  | .ret (some e) => Expr.addrTaken e
  | .init x steps => (if steps.isEmpty then [] else [x]) ++ InitStep.arrAddrTaken steps
  | .block _ body => Stmt.arrAddrTaken body
  | .ite c t e => Expr.addrTaken c ++ Stmt.addrTaken t ++ Stmt.addrTaken e
  | .while c b | .doWhile b c | .switch c b => Expr.addrTaken c ++ Stmt.addrTaken b
  | .for c st b _ =>
    (match c with | some c => Expr.addrTaken c | none => []) ++
    (match st with | some st => Expr.addrTaken st | none => []) ++ Stmt.addrTaken b
  | .case _ _ b | .default b | .label _ b => Stmt.addrTaken b
  | .vlaBound _ e | .vlaAlloc _ e _ | .computedGoto e => Expr.addrTaken e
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
taken as one that could have been declared `register` and is
uninitialised (C17 6.3.2.1p2): a named object (not a compound literal or
other unnamed object) that the function never takes the address of,
declares with an initialiser or assigns to (`Stmt.addrTaken`), declared
with no alignment (`explicitAlign`, which records `_Alignas`, C17 6.7.5p2:
a `register` declaration has none, and GNU `aligned` too), that
the frontend does not mark `notRegisterable` (`&`, an array's decay or an
alignment specifier the body no longer shows, `_Alignas(0)` among them),
other than a parameter. A parameter is initialised on entry by its argument
(6.9.1p10, `BindParams`), even where the argument's representation
carries indeterminate bytes, so it is not. -/
def regLikeIn (fb : FunctionBody) (lv : LocalVar) : Bool :=
  lv.source != "" && lv.explicitAlign.isNone && !lv.notRegisterable && !fb.params.any (·.var.name == lv.name) && !(Stmt.addrTaken fb.body).contains lv.name

end VerifiedCC.C
