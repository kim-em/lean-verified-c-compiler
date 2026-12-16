/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Slice
import VerifiedCCSpec.C.Step

/-!
# `Typed`: the typing facts the first slice's lowering uses

`docs/design/COMPILER-ARCH.md`, *Lowering*, *Totality*: until the
frontend's `WellTyped` judgement exists (lean-c-frontend milestones 5
and 6), the totality of the lowering is proved from this decidable
predicate on the AST, which states exactly the typing facts the lowering
relies on; later `WellTyped p → Typed p` is proved, and `Typed`
disappears from the premises. It is about the AST only, never about the
lowering's result.

The facts, all at the slice's types (`Slice.Ty`: the integer types of
`Slice.intKindOk` and pointers; `QualType.slice?`):

* every variable a function uses is one of its parameters or locals
  (`local`), or a symbol the unit declares (`global`);
* an integer constant is a value of its integer type (`constOk`; a
  `_Bool` constant is 0 or 1);
* a conversion to `_Bool` is `toBool` of a scalar, and no other
  conversion has the type `_Bool`; no compound assignment or `++`/`--`
  stores to a `_Bool` (their conversion back would be to `_Bool`);
* every operator's operands and result have the types its node
  prescribes (`docs/AST.md` of the frontend): an integer type for the
  integer operators, performed in that type's signedness and width
  (`arithOk`, `cmpOk`), the same type for both operands but a shift's
  right one (`rightOk`), `int` for the result of a comparison and of
  `!`, `&&`, `||`, pointers for pointer arithmetic and
  comparison (with a positive element size), the left operand's type for an assignment's right operand
  and result, the function type's parameter types for a call's arguments
  and its result type for the call, whose function type is compatible
  with the callee's declaration in the unit (`calleeCompat`); a compound assignment converts by
  the conversions C17 6.5.16.2p3 makes (`compoundConv`);
* an lvalue conversion, `&`, an assignment or an increment is applied to
  a designator (a variable or `*e`); a call is to a named function;
* an expression used for its value has a value (a slice type, not
  `void`), including the operand of a null pointer constant; a `void`
  expression has no value: a `void` `?:` has `void` operands, a `void`
  comma a `void` right operand;
* an initialisation names an object of the function and initialises a
  subobject that exists with a value of the subobject's type; every block
  names objects of the function;
* `return e` returns a value of the function's result type, `return;`
  occurs in a `void` function;
* every automatic object a statement names is in scope there: a
  parameter, or a local of an enclosing block (`stmtScoped`);
* the controlling expression of an `if`, `while`, `do` or `for` is
  scalar, and that of a `switch` has an integer type, of which every
  `case` value of the `switch` is a value (`caseRanges`); C17's
  constraints on `switch` hold (`switches`: labels only inside a
  `switch`, a promoted controlling expression, distinct `case` values,
  non-empty ranges, at most one `default`); every `break`
  is inside a loop or `switch` of the function, and every `continue`
  inside a loop (`jumps`; C17 6.8.6.3p1, 6.8.6.2p1);
* each parameter and each local has an object type of the slice, and
  their names are distinct; each local is an object of at most one
  block and no parameter is (so that the lowering's slots are each bound
  once);
* every global object has a type of positive size (C17 6.7.6.2p1:
  `int a[0]` is a constraint violation; the startup memory's blocks of
  the units' objects then have positive sizes).

Owner: lane A.
-/

namespace VerifiedCC.Frontend.Typed

open CFrontend CFrontend.Ast
open VerifiedCC.Frontend.Slice (Ty QualType.slice? QualType.object? isVoidTy)

/-- The context of a function body: the target, the unit, and the types
of the function's objects. -/
structure Ctx where
  T : Target := Target.x86_64_linux
  P : Program
  vars : List LocalVar

/-- The type of the object `x` of the function. -/
def Ctx.varTy (X : Ctx) (x : String) : Option QualType := (X.vars.find? (·.name == x)).map (·.type)

/-- The slice type of an expression. -/
def tyOf (e : Expr) : Option Ty := QualType.slice? e.ty

/-- `e` has the slice type `int`. -/
def isInt (e : Expr) : Bool := tyOf e == some (.int .int)

/-- `e` has a slice pointer type (to a slice type, or to a structure or
union). -/
def isPtr (e : Expr) : Bool :=
  match tyOf e with
  | some (.ptr _) => true
  | _ => false

/-- `e` has a slice type (it has a value that is a scalar). -/
def isScalar (e : Expr) : Bool := (tyOf e).isSome

def qIsInt (q : QualType) : Bool := QualType.slice? q == some (.int .int)

def qIsPtr (q : QualType) : Bool :=
  match QualType.slice? q with
  | some (.ptr _) => true
  | _ => false

/-- `q` is an integer type of the slice. -/
def qIsIntTy (q : QualType) : Bool :=
  match QualType.slice? q with
  | some (.int _) => true
  | _ => false

/-- `e` has an integer type of the slice. -/
def isIntTy (e : Expr) : Bool := qIsIntTy e.ty

/-- `q` is `_Bool`. -/
def qIsBool (q : QualType) : Bool := QualType.slice? q == some (.int .bool)

/-- The arithmetic kind of an integer type: signed or unsigned, at its
width (the frontend's `ArithKind` of an operation performed in it). -/
def kindOf (k : IntKind) : ArithKind :=
  if Target.x86_64_linux.isSigned k then .signed (Target.x86_64_linux.intWidth k)
  else .unsigned (Target.x86_64_linux.intWidth k)

/-- The operation of kind `k` is performed in the integer type `τ`: `k`
is the signedness and width of `τ` (the lowering computes in `τ`'s
lowered type and checks this, `Lower.checkKind`). Never in `_Bool`, which
the integer promotions make `int` (C17 6.3.1.1p2), and whose width (1)
is not that of its lowered type. -/
def arithOk (k : ArithKind) : Option Ty → Bool
  | some (.int ik) => ik != .bool && decide (k = kindOf ik)
  | _ => false

/-- An integer comparison of kind `k` is made in the integer type `τ`
(not `_Bool`, as `arithOk`). -/
def cmpOk (k : CmpKind) : Option Ty → Bool
  | some (.int ik) =>
    ik != .bool && decide (k = if Target.x86_64_linux.isSigned ik then .signed (Target.x86_64_linux.intWidth ik)
      else .unsigned (Target.x86_64_linux.intWidth ik))
  | _ => false

/-- The right operand of `op` against the left one: of the same type,
except for a shift, whose right operand has its own promoted integer type
(C17 6.5.7p3). -/
def rightOk (op : ArithOp) (a b : Expr) : Bool :=
  match op with
  | .shl | .shr => isIntTy b
  | _ => tyOf b == tyOf a

/-- The right operand of a compound assignment `l op= r` computed in
`ct`: of type `ct`, except for a shift (`rightOk`). -/
def rightOkC (op : ArithOp) (r : Expr) (ct : QualType) : Bool :=
  match op with
  | .shl | .shr => isIntTy r
  | _ => tyOf r == QualType.slice? ct

/-- An integer constant is a value of its integer type (C17 6.4.4.1p5:
the type of a constant is one that can represent it). -/
def constOk (ty : QualType) (v : Int) : Bool :=
  match QualType.slice? ty with
  | some (.int k) => decide (VerifiedCC.C.InRange Target.x86_64_linux k v)
  | _ => false

/-- The integer conversion kinds. -/
def intConv : ConvKind → Bool
  | .intPromotion | .usualArith | .defaultArgPromotion | .assign | .cast => true
  | _ => false

/-- The conversions of a compound assignment `E1 op= E2` on `int`, as
C17 6.5.16.2p3 makes it `E1 = E1 op (E2)`: `E1` is converted to the
computation type by the usual arithmetic conversions (6.3.1.8), or, for
a shift, by the integer promotions (6.5.7p3); the result is converted
back as if by assignment (6.5.16.1p2). Never `toBool` or a pointer
conversion: the lowering converts both by `convTo`. -/
def compoundConv (toCompute fromCompute : ConvKind) : Bool :=
  (toCompute == .usualArith || toCompute == .intPromotion) && fromCompute == .assign

/-- A function type of the slice: prototyped (`Slice.checkFunType`), its
parameters and result slice types (or `void`). A call's type is
prototyped, so C's check of an external call against the environment's
definition gives the call's signature to every declaration
(`Proof.Common.extSigOK_of_extCallOK`). -/
def funTypeOk (f : FunType) : Bool :=
  f.prototyped && f.params.all (fun q => (QualType.slice? q).isSome) &&
    ((QualType.slice? f.ret).isSome || isVoidTy f.ret)

/-- The result type of a function type, as an expression's: the call has
it. -/
def retMatches (f : FunType) (ty : QualType) : Bool :=
  QualType.slice? f.ret == QualType.slice? ty && isVoidTy f.ret == isVoidTy ty

/-- The function type a call is made through is compatible with the
callee's declaration in the unit (C17 6.5.2.2p2: the arguments agree
with the parameters of the called function's prototype; 6.5.2.2p9: a
call through a type not compatible with the function's is undefined;
6.7.6.3p15: function type compatibility, `C.funCompat`). The frontend
calls through the type of the function designator, which is its
declaration's, so this holds of its output; it ties the signature the
lowering gives a direct call (`sigOf?` of the call's type) to the
signature of the unit's declaration (`sigOf?` of its type). -/
def calleeCompat (X : Ctx) (fty : FunType) : Expr → Bool
  | .mk (.conv .functionDecay (.mk (.var (.global f)) _ _ _) _ _) _ _ _ =>
    match X.P.functions.toList.find? (·.symbol == f) with
    | some d => C.funCompat d.type fty
    | none => false
  | _ => false

/-- The member `i` of the structure or union `c` of the unit exists, at
an offset below `2 ^ 62` (the lowering adds it to the address of the
structure as a 64-bit offset; `Slice.checkComps` rejects a larger one,
an implementation limit as `Bounds`'s bound of objects). -/
def memberOk (X : Ctx) (c i : Nat) : Bool :=
  match C.memberOf X.P.composites c i with
  | some mb => decide (mb.offset < 2 ^ 62)
  | none => false

/-- The operand of a byte-swap or bit-count builtin of width `w` (in
bits; `C.bitBuiltin`): an unsigned integer type of the slice
(`Slice.intKindOk`: not a bit-field width type) of that width, not
`_Bool`, as the frontend converts it (lean-c-frontend `docs/AST.md`,
*Builtins*). -/
def bitOperandOk (w : Nat) : Option Ty → Bool
  | some (.int k) => Slice.intKindOk k && k != .bool && !Target.x86_64_linux.isSigned k &&
      Target.x86_64_linux.intWidth k == w
  | _ => false

/-- The byte swap and bit counts of the slice, at the widths of GCC's
builtins (`C.bitBuiltin`), with the result type: the operand's for a
byte swap, `int` for a count. -/
def bitBuiltinOk (b : Builtin) (arg res : Option Ty) : Bool :=
  match b with
  | .bswap w => (w == 16 || w == 32 || w == 64) && bitOperandOk w arg && res == arg
  | .clz w | .ctz w | .popcount w => (w == 32 || w == 64) && bitOperandOk w arg && res == some (.int .int)
  | _ => false

/-- The object an overflow-checking builtin stores to (`C.ovfTarget`)
has an unqualified integer type of the slice, so that the lowering has
its type, and the store is not volatile. -/
def ovfTargetOk (es : List Expr) : Bool :=
  match C.ovfTarget es with
  | some (k, pq) => QualType.slice? pq == some (.int k)
  | none => false

mutual
/-- The typing facts of an expression (the node at its type). -/
def expr (X : Ctx) : Expr → Bool
  | .mk node ty _ _ => node' X ty node

def node' (X : Ctx) (ty : QualType) : ExprNode → Bool
  | .intConst v => qIsIntTy ty && constOk ty v
  -- `sizeof` and `_Alignof` of a type that is not a variable length array:
  -- integer constants (C17 6.5.3.4p2, p3), of type `size_t`.
  | .sizeofType _ v | .alignofType _ v => qIsIntTy ty && constOk ty v
  | .conv .lvalue e _ _ => lvalue X e && isScalar e && QualType.slice? ty == tyOf e
  | .conv .arrayDecay e _ _ => lvalue X e && qIsPtr ty
  | .conv .toVoid e _ _ => expr X e && isVoidTy ty
  -- A null pointer constant is an integer constant expression or such an
  -- expression cast to `void *` (C17 6.3.2.3p3), never a `void`
  -- expression, whose nonexistent value shall not be used (6.3.2.2p1).
  | .conv .nullToPointer e _ _ => expr X e && isScalar e && qIsPtr ty
  | .conv .pointerToPointer e _ _ => expr X e && isPtr e && qIsPtr ty
  -- A scalar to `_Bool` (C17 6.3.1.2).
  | .conv .toBool e _ _ => expr X e && isScalar e && qIsBool ty
  -- Between integer types, never to `_Bool` (whose conversion is
  -- `toBool`, not `convInt`'s truncation by the lowering's `convTo`).
  | .conv k e _ _ => intConv k && expr X e && isIntTy e && (qIsIntTy ty && !qIsBool ty)
  | .unary _ k e => arithOk k (tyOf e) && expr X e && isIntTy e && QualType.slice? ty == tyOf e
  | .logNot e => expr X e && isScalar e && qIsInt ty
  | .arith op k a b _ => arithOk k (tyOf a) && expr X a && expr X b && isIntTy a && rightOk op a b &&
      QualType.slice? ty == tyOf a
  | .cmp _ .pointer a b _ => expr X a && expr X b && isPtr a && isPtr b && qIsInt ty
  | .cmp _ k a b _ => cmpOk k (tyOf a) && expr X a && expr X b &&
      isIntTy a && tyOf b == tyOf a && qIsInt ty
  -- A positive element size: an index of 64 bits that does not fit
  -- `ptrdiff_t` then moves the pointer out of every object (C17 6.5.6p8).
  | .ptrAdd p i sz _ => expr X p && expr X i && isPtr p && isIntTy i && qIsPtr ty && decide (0 < sz)
  | .logAnd a b | .logOr a b => expr X a && expr X b && isScalar a && isScalar b && qIsInt ty
  -- A `void` conditional has `void` operands (C17 6.5.15p3: a `void`
  -- operand pairs only with another; p5: the result is `void` then, and
  -- only then), so that it has no value.
  | .cond c a b => expr X c && isScalar c && expr X a && expr X b &&
      (isVoidTy ty && isVoidTy a.ty && isVoidTy b.ty ||
        (QualType.slice? ty).isSome && tyOf a == QualType.slice? ty && tyOf b == QualType.slice? ty)
  -- A comma has the type of its right operand (C17 6.5.17p2), so a `void`
  -- comma has a `void` right operand and no value.
  | .comma a b => expr X a && expr X b &&
      (isVoidTy ty && isVoidTy b.ty || (QualType.slice? ty).isSome && tyOf b == QualType.slice? ty)
  | .addrOf e => lvalue X e && qIsPtr ty
  | .assign l r => lvalue X l && isScalar l && expr X r && tyOf r == tyOf l && QualType.slice? ty == tyOf l
  | .compoundAssign op k l r ct c₁ c₂ _ => arithOk k (QualType.slice? ct) && lvalue X l && isIntTy l &&
      expr X r && rightOkC op r ct && qIsIntTy ct && QualType.slice? ty == tyOf l &&
      (compoundConv c₁ c₂ && !qIsBool l.ty)
  | .ptrCompoundAssign l i sz _ => lvalue X l && isPtr l && expr X i && isIntTy i && QualType.slice? ty == tyOf l &&
      decide (0 < sz)
  | .incDec _ _ l k ct _ => arithOk k (QualType.slice? ct) && lvalue X l && isIntTy l && qIsIntTy ct &&
      (QualType.slice? ty == tyOf l && !qIsBool l.ty)
  | .ptrIncDec _ _ l _ => lvalue X l && isPtr l && QualType.slice? ty == tyOf l
  | .call fn args fty => callee X fn && funTypeOk fty && retMatches fty ty && args.size == fty.params.length &&
      argList X args.toList fty.params && calleeCompat X fty fn
  -- A byte swap or bit count of one operand (`bitBuiltinOk`), and
  -- `__builtin_unreachable()` and `__builtin_trap()`, of type `void`.
  | .builtin b ⟨[e]⟩ _ _ => expr X e && bitBuiltinOk b (tyOf e) (QualType.slice? ty)
  | .builtin b ⟨[]⟩ _ _ => (b == .unreachable || b == .trap) && isVoidTy ty
  -- An overflow-checking addition, subtraction or multiplication
  -- (`C.Red.overflow`): two integer operands and a
  -- pointer to an unqualified integer type of the slice (`ovfTargetOk`),
  -- of type `_Bool`.
  | .builtin (.overflow _) ⟨[a, b, p]⟩ _ _ => expr X a && expr X b && expr X p && isIntTy a &&
      isIntTy b && isPtr p && ovfTargetOk [a, b, p] && qIsBool ty
  | _ => false

/-- A designator the lowering takes the address of. -/
def lvalue (X : Ctx) : Expr → Bool
  | .mk (.var (.local x)) _ _ _ => (X.varTy x).isSome
  | .mk (.var (.global s)) _ _ _ => (C.declLinkage X.P s).isSome
  | .mk (.deref e _) _ _ _ => expr X e && isPtr e
  | .mk (.member e c i) _ _ _ => lvalue X e && decide (e.cat = .lvalue) && memberOk X c i
  | _ => false

/-- The callee of a call: a named function the unit declares. -/
def callee (X : Ctx) : Expr → Bool
  | .mk (.conv .functionDecay (.mk (.var (.global f)) _ _ _) _ _) _ _ _ => (C.declLinkage X.P f).isSome
  | _ => false

/-- The arguments of a call, each of its parameter's type. -/
def argList (X : Ctx) : List Expr → List QualType → Bool
  | [], [] => true
  | e :: es, q :: qs => expr X e && tyOf e == QualType.slice? q && (QualType.slice? q).isSome && argList X es qs
  | _, _ => false
end

/-- The subobject at offset `off`, of type `sty`, lies within the object
of type `ty`: both have sizes, and it ends before the object does (the
frontend's layout puts every member and element within its object). -/
def fits (X : Ctx) (ty : QualType) (off : Nat) (sty : QualType) : Bool :=
  match C.objSize X.T X.P.composites sty.ty, C.objSize X.T X.P.composites ty.ty with
  | some n, some N => decide (off + n ≤ N)
  | _, _ => false

/-- An initialisation step of the object of type `ty`: the subobject
exists (`C.subobject`) within the object (`fits`), and a store stores a
value of its type; a zero initialisation zeroes an object of the slice
(a scalar, a structure or union, or an array of either) with no volatile
part (`C.hasVolatile`: the slice has no volatile objects, and zeroing one
is a volatile write, `C.Step.initZeroVol`). -/
def initStep (X : Ctx) (ty : QualType) : InitStep → Bool
  | .store path e => match C.subobject X.T X.P.composites ty path.toList with
    | some (off, sty) => (QualType.slice? sty).isSome && expr X e && tyOf e == QualType.slice? sty &&
        fits X ty off sty
    | none => false
  | .zero path => match C.subobject X.T X.P.composites ty path.toList with
    | some (off, sty) => fits X ty off sty && !C.hasVolatile sty
    | none => false
  | .string _ _ _ => false

mutual
/-- The ranges of the `case` labels of a statement, outside nested
`switch`es (those of the `switch` whose body it is), in order. -/
def caseRanges : Stmt → List (Int × Int)
  | .case lo hi s => (lo, hi) :: caseRanges s
  | .default s | .label _ s => caseRanges s
  | .block _ body => caseRangesArr body
  | .ite _ t e => caseRanges t ++ caseRanges e
  | .while _ b | .doWhile b _ | .for _ _ b _ => caseRanges b
  | .vlaExit _ j => caseRanges j
  | .switch _ _ | .expr _ | .init _ _ | .goto _ | .break | .continue | .ret _ | .null
  | .vlaBound .. | .vlaAlloc .. | .vlaFree _ | .vmDecl _ | .vmStatic .. | .asm .. | .pragma _ => []

def caseRangesArr : Array Stmt → List (Int × Int)
  | ⟨ss⟩ => caseRangesList ss

def caseRangesList : List Stmt → List (Int × Int)
  | [] => []
  | s :: ss => caseRanges s ++ caseRangesList ss
end

mutual
/-- The typing facts of a statement of a function with result type `ret`. -/
def stmt (X : Ctx) (ret : QualType) : Stmt → Bool
  | .expr e => expr X e
  | .init x steps => match X.varTy x with
    | some ty => (C.initPre ty steps).all (initStep X ty)
    | none => false
  | .block xs body => xs.toList.all (fun x => (X.varTy x).isSome) && stmts X ret body
  | .ite c t e => expr X c && isScalar c && stmt X ret t && stmt X ret e
  | .while c b => expr X c && isScalar c && stmt X ret b
  | .doWhile b c => expr X c && isScalar c && stmt X ret b
  | .for c st b _ =>
    (match c with
      | some c => expr X c && isScalar c
      | none => true) &&
    (match st with
      | some e => expr X e
      | none => true) && stmt X ret b
  | .break | .continue => true
  | .ret (some e) => expr X e && (QualType.slice? ret).isSome && tyOf e == QualType.slice? ret
  | .ret none => isVoidTy ret
  | .null => true
  | .switch e b => expr X e && isIntTy e && stmt X ret b &&
      (caseRanges b).all fun r => constOk e.ty r.1 && constOk e.ty r.2
  | .case _ _ s | .default s | .label _ s => stmt X ret s
  | .goto _ => true
  | .vlaBound .. | .vlaAlloc .. | .vlaFree _ | .vlaExit .. | .vmDecl _ | .vmStatic .. | .asm ..
  | .pragma _ => false

def stmts (X : Ctx) (ret : QualType) : Array Stmt → Bool
  | ⟨ss⟩ => stmtList X ret ss

def stmtList (X : Ctx) (ret : QualType) : List Stmt → Bool
  | [] => true
  | s :: ss => stmt X ret s && stmtList X ret ss
end

mutual
/-- The objects the blocks of a statement name, each occurrence. -/
def blockVars : Stmt → List String
  | .block xs body => xs.toList ++ blockVarsArr body
  | .ite _ t e => blockVars t ++ blockVars e
  | .while _ b | .doWhile b _ | .for _ _ b _ | .switch _ b | .case _ _ b | .default b | .label _ b => blockVars b
  | .vlaExit _ j => blockVars j
  | _ => []

def blockVarsArr : Array Stmt → List String
  | ⟨ss⟩ => blockVarsList ss

def blockVarsList : List Stmt → List String
  | [] => []
  | s :: ss => blockVars s ++ blockVarsList ss
end

mutual
/-- The automatic objects an expression names (`var (.local x)`), in
every form the frontend has. -/
def exprLocals : Expr → List String
  | .mk n _ _ _ => nodeLocals n

def nodeLocals : ExprNode → List String
  | .var (.local x) => [x]
  | .var (.global _) | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ => []
  | .vlaSizeof _ e | .conv _ e _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ => exprLocals e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ | .atomicExchange a b _ | .atomicRMW _ a b _ _ =>
      exprLocals a ++ exprLocals b
  | .cond c t e | .vmPtrAdd c t e _ | .vmPtrDiff c t e | .atomicCompareExchange c t e _ _ _ =>
      exprLocals c ++ exprLocals t ++ exprLocals e
  | .call f args _ => exprLocals f ++ exprArrLocals args
  | .builtin _ args _ _ => exprArrLocals args
  | .compoundLit _ _ | .stmtExpr _ _ _ => []

def exprArrLocals : Array Expr → List String
  | ⟨es⟩ => exprListLocals es

def exprListLocals : List Expr → List String
  | [] => []
  | e :: es => exprLocals e ++ exprListLocals es
end

/-- The objects an expression names are in scope. -/
def exprScoped (inScope : List String) (e : Expr) : Bool := (exprLocals e).all (· ∈ inScope)

mutual
/-- Every automatic object a statement names is in scope: a parameter,
or a local of an enclosing block (`inScope`), so that it has an instance
whenever the statement runs (the C semantics binds a block's objects on
entry, `AllocLocals`, and has no rule for a variable without one; the
lowering names its slot). -/
def stmtScoped (inScope : List String) : Stmt → Bool
  | .expr e => exprScoped inScope e
  | .init x steps => x ∈ inScope && steps.toList.all fun
      | .store _ e => exprScoped inScope e
      | _ => true
  | .block xs body => stmtArrScoped (inScope ++ xs.toList) body
  | .ite c t e => exprScoped inScope c && stmtScoped inScope t && stmtScoped inScope e
  | .while c b | .doWhile b c => exprScoped inScope c && stmtScoped inScope b
  | .for c st b _ =>
    (match c with
      | some c => exprScoped inScope c
      | none => true) &&
    (match st with
      | some e => exprScoped inScope e
      | none => true) && stmtScoped inScope b
  | .ret (some e) => exprScoped inScope e
  | .ret none | .null | .break | .continue => true
  | .switch e b => exprScoped inScope e && stmtScoped inScope b
  | .case _ _ s | .default s | .label _ s => stmtScoped inScope s
  | .goto _ => true
  | .vlaBound .. | .vlaAlloc .. | .vlaFree _ | .vlaExit .. | .vmDecl _ | .vmStatic .. | .asm ..
  | .pragma _ => false

def stmtArrScoped (inScope : List String) : Array Stmt → Bool
  | ⟨ss⟩ => stmtListScoped inScope ss

def stmtListScoped (inScope : List String) : List Stmt → Bool
  | [] => true
  | s :: ss => stmtScoped inScope s && stmtListScoped inScope ss
end

mutual
/-- Every `break` of the statement is inside a loop or `switch` of it,
or, where `brk`, the statement is inside one; every `continue` is inside
a loop of it, or, where `cont`, the statement is inside one (C17
6.8.6.3p1, 6.8.6.2p1): so the C semantics' `Cont.breakOut` and
`Cont.continueAt` find their targets, and the lowering their exits. -/
def jumps (brk cont : Bool) : Stmt → Bool
  | .break => brk
  | .continue => cont
  | .block _ body => jumpsArr brk cont body
  | .ite _ t e => jumps brk cont t && jumps brk cont e
  | .while _ b | .doWhile b _ | .for _ _ b _ => jumps true true b
  | .switch _ b => jumps true cont b
  | .case _ _ b | .default b | .label _ b => jumps brk cont b
  | _ => true

def jumpsArr (brk cont : Bool) : Array Stmt → Bool
  | ⟨ss⟩ => jumpsList brk cont ss

def jumpsList (brk cont : Bool) : List Stmt → Bool
  | [] => true
  | s :: ss => jumps brk cont s && jumpsList brk cont ss
end

mutual
/-- The names of a statement's labels, in source order, everywhere (a
`goto` finds a label inside loops, `if` arms and nested `switch`es,
6.2.1p3). -/
def labelNames : Stmt → List String
  | .label l s => l :: labelNames s
  | .case _ _ s | .default s => labelNames s
  | .block _ body => labelNamesArr body
  | .ite _ t e => labelNames t ++ labelNames e
  | .while _ b | .doWhile b _ | .for _ _ b _ | .switch _ b => labelNames b
  -- The semantics' jump (`C.seek`) does not enter the statements outside
  -- the slice (`vlaExit` among them), so their labels are none.
  | .expr _ | .init _ _ | .goto _ | .break | .continue | .ret _ | .null
  | .vlaBound .. | .vlaAlloc .. | .vlaFree _ | .vlaExit .. | .vmDecl _ | .vmStatic .. | .asm ..
  | .pragma _ => []

def labelNamesArr : Array Stmt → List String
  | ⟨ss⟩ => labelNamesList ss

def labelNamesList : List Stmt → List String
  | [] => []
  | s :: ss => labelNames s ++ labelNamesList ss
end

mutual
/-- The labels of a statement's `goto`s. -/
def gotoNames : Stmt → List String
  | .goto l => [l]
  | .label _ s | .case _ _ s | .default s => gotoNames s
  | .block _ body => gotoNamesArr body
  | .ite _ t e => gotoNames t ++ gotoNames e
  | .while _ b | .doWhile b _ | .for _ _ b _ | .switch _ b => gotoNames b
  | .vlaExit _ j => gotoNames j
  | .expr _ | .init _ _ | .break | .continue | .ret _ | .null
  | .vlaBound .. | .vlaAlloc .. | .vlaFree _ | .vmDecl _ | .vmStatic .. | .asm .. | .pragma _ => []

def gotoNamesArr : Array Stmt → List String
  | ⟨ss⟩ => gotoNamesList ss

def gotoNamesList : List Stmt → List String
  | [] => []
  | s :: ss => gotoNames s ++ gotoNamesList ss
end

/-- The labels of a function body are distinct (6.8.1p3) and every
`goto` names one of them (6.8.6.1p1): so the C semantics' `seek` finds
a `goto`'s target, and the lowering numbers it. -/
def labelsOk (body : Stmt) : Bool :=
  (labelNames body).Nodup && (gotoNames body).all (· ∈ labelNames body)

/-! ### The constraints of `switch` (issue #72)

C17's constraints on `switch` statements and their labels, checked of
the elaborated unit itself, so that a caller of the AST API need not rely
on the frontend's `WellTyped` for them. -/

/-- An integer type of the slice that the integer promotions leave
unchanged (C17 6.3.1.1p2): not `_Bool`, a character type or a `short`. -/
def promotedTy (q : QualType) : Bool :=
  match QualType.slice? q with
  | some (.int k) => !([IntKind.bool, .char, .schar, .uchar, .short, .ushort].contains k)
  | _ => false

/-- The `case` ranges `rs` are each non-empty (`lo ≤ hi`, the GNU range
`case lo ... hi`, C17's `case v` being `lo = hi`) and pairwise disjoint:
no two labels of one `switch` have the same value (C17 6.8.4.2p3). -/
def casesDistinct : List (Int × Int) → Bool
  | [] => true
  | r :: rs => decide (r.1 ≤ r.2) && rs.all (fun s => decide (r.2 < s.1) || decide (s.2 < r.1)) && casesDistinct rs

mutual
/-- The number of `default` labels of a statement, outside nested
`switch`es. -/
def defaultCount : Stmt → Nat
  | .default s => defaultCount s + 1
  | .case _ _ s | .label _ s => defaultCount s
  | .block _ body => defaultCountArr body
  | .ite _ t e => defaultCount t + defaultCount e
  | .while _ b | .doWhile b _ | .for _ _ b _ => defaultCount b
  | .vlaExit _ j => defaultCount j
  | .switch _ _ | .expr _ | .init _ _ | .goto _ | .break | .continue | .ret _ | .null
  | .vlaBound .. | .vlaAlloc .. | .vlaFree _ | .vmDecl _ | .vmStatic .. | .asm .. | .pragma _ => 0

def defaultCountArr : Array Stmt → Nat
  | ⟨ss⟩ => defaultCountList ss

def defaultCountList : List Stmt → Nat
  | [] => 0
  | s :: ss => defaultCount s + defaultCountList ss
end

mutual
/-- C17's constraints on `switch`, in a statement inside a `switch` of
the function where `inSw`: a `case` or `default` label only inside a
`switch` (6.8.1p2); each `switch`'s controlling expression promoted
(6.8.4.2p5: the elaborated expression has a promoted type), its `case`
values distinct and its ranges non-empty (6.8.4.2p3, `casesDistinct`),
and at most one `default` (6.8.4.2p3). -/
def switches (inSw : Bool) : Stmt → Bool
  | .switch e b => promotedTy e.ty && casesDistinct (caseRanges b) && decide (defaultCount b ≤ 1) &&
      switches true b
  | .case _ _ s | .default s => inSw && switches inSw s
  | .label _ s => switches inSw s
  | .block _ body => switchesArr inSw body
  | .ite _ t e => switches inSw t && switches inSw e
  | .while _ b | .doWhile b _ | .for _ _ b _ => switches inSw b
  | .vlaExit _ j => switches inSw j
  | .expr _ | .init _ _ | .goto _ | .break | .continue | .ret _ | .null
  | .vlaBound .. | .vlaAlloc .. | .vlaFree _ | .vmDecl _ | .vmStatic .. | .asm .. | .pragma _ => true

def switchesArr (inSw : Bool) : Array Stmt → Bool
  | ⟨ss⟩ => switchesList inSw ss

def switchesList (inSw : Bool) : List Stmt → Bool
  | [] => true
  | s :: ss => switches inSw s && switchesList inSw ss
end

/-- The typing facts of a function definition: no parameter is a
`_Bool`, and its parameters and locals have distinct names and object
types with a positive size (`objSize`, structures and unions of the
unit's table included) and a positive alignment dividing 16 (the
frame's, which the lowering's slots keep). C converts an argument to its
parameter's type at entry (`C.entryVal`), which for `_Bool` is a
comparison with 0 that the lowered entry, which stores the argument as
it is, would need the argument's value to be 0 or 1 for, a fact about
C's values of type `_Bool` that the proof does not track
(docs/C-SEMANTICS.md, *Known restrictions*). -/
def func (T : Target) (P : Program) (f : FunctionDecl) (b : FunctionBody) : Bool :=
  let vars := b.params.toList.map (·.var) ++ b.locals.toList
  let X : Ctx := { T, P, vars }
  b.params.toList.all (fun p => !qIsBool p.var.type) &&
  (vars.map (·.name)).Nodup &&
  vars.all (fun v => (C.objSize T P.composites v.type.ty).isSome && 0 < v.align &&
    (decide (16 % v.align = 0) && (C.objSize T P.composites v.type.ty).all (0 < ·))) &&
  b.params.toList.all (fun p => (QualType.slice? p.var.type).isSome) &&
  b.params.toList.map (fun p => QualType.slice? p.var.type) == f.type.params.map QualType.slice? &&
  funTypeOk f.type &&
  (b.params.toList.map (·.var.name) ++ blockVars b.body).Nodup &&
  stmt X f.type.ret b.body &&
  stmtScoped (b.params.toList.map (·.var.name)) b.body &&
  jumps false false b.body && labelsOk b.body

/-- A function type with a signature of the slice: its parameters and
result slice types (or `void`), so that the lowering gives it a signature
(`Lower.sigOf?`). (`funTypeOk` also asks a prototype.) -/
def sliceSig (f : FunType) : Bool :=
  f.params.all (fun q => (QualType.slice? q).isSome) && ((QualType.slice? f.ret).isSome || isVoidTy f.ret)

/-- Every function declaration the unit uses (`C.usedSyms`, as
`Lower.unit` keeps it in the lowered unit's `decls`) and does not define
has a signature of the slice (`sliceSig`), so that the lowering gives it
a signature (`Lower.sigOf?`) and keeps it: the startup memory's block of
a function the environment defines is then a declaration of the lowered
units (`Bridge.StartBlock.size`, `func`). `Slice` checks the
declarations its own references reach; this states it for the C
semantics' notion of use. -/
def usedDeclsOk (p : Program) : Bool :=
  p.functions.toList.all fun f => f.body.isSome || !(C.usedSyms p).contains f.symbol || sliceSig f.type

/-- **`Typed`**: the functions the unit defines have distinct symbols,
and so do all its functions (one entry per function, so that the C
semantics' `Linked.funDefIn` finds its definition),
the typing facts the lowering uses hold for each of them, every
declaration the unit uses is prototyped (as `Slice` checks; the
lowering's `decls`, `Lower.unit`, are those declarations), with a
signature of the slice (`usedDeclsOk`), every
global object the unit defines, or declares and uses (`C.usedSyms`, as
`Lower.unit` keeps them: the objects that get a startup block or reach
the lowering), has a type of positive size (C17 6.7.6.2p1: an array's
length is greater than zero, so `int a[0]` is a constraint violation).
Every function body meets C17's constraints on `switch` (`switches`,
issue #72).
(Every global's alignment being a positive power of two is the source
restriction `Bounds.alignPow2`: the frontend's `WellTyped` does not
state it, so it is not a typing fact; PR 21's fourth review.) An unused declaration takes no part in the program, so it
may have a type without a size here (a `double`, or an array of unknown
length). -/
def check (p : Program) : Bool :=
  (p.functions.toList.filterMap fun f => if f.body.isSome then some f.symbol else none).Nodup &&
  (p.functions.toList.map (·.symbol)).Nodup &&
  (p.globals.toList.filter fun g => g.status != .declaration || (C.usedSyms p).contains g.symbol).all
    (fun g => (C.objSize Target.x86_64_linux p.composites g.type.ty).any (0 < ·)) &&
  p.functions.toList.all (fun f => match f.body with
    | some b => func Target.x86_64_linux p f b
    | none => !(C.usedSyms p).contains f.symbol || f.type.prototyped) &&
  usedDeclsOk p &&
  p.functions.toList.all (fun f => match f.body with
    | some b => switches false b.body
    | none => true)

end VerifiedCC.Frontend.Typed

namespace VerifiedCC.Frontend

/-- **`Typed`**, decidable: the typing facts of the first slice's
lowering (`Typed.check`). -/
def Typed (p : CFrontend.Ast.Program) : Prop := Typed.check p = true

instance (p : CFrontend.Ast.Program) : Decidable (Typed p) := inferInstanceAs (Decidable (_ = true))

end VerifiedCC.Frontend
