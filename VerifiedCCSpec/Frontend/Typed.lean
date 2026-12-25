/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Slice
import VerifiedCCSpec.C.Step

/-!
# `Typed`: the typing facts the first slice's lowering uses

`docs/design/COMPILER-ARCH.md`, *Lowering*, *Totality*: this decidable
predicate on the AST states typing facts the lowering's proofs use, and
is one of the premises of the lowering's totality
(`Proof.Lower.total`; see it for the others). Against the frontend's
`WellTyped` judgement, `WellTyped Target.x86_64_linux p → InSlice p →
Typed p` is proved (`Proof.WellTyped.typed_of`), and
`Main.TotalWTStatement` takes `WellTyped` where
`Main.TotalIntakeStatement` takes `Typed` and `Scoped` (see the two
statements). It is about the AST only,
never about the lowering's result.

The facts, at the slice's types (`Slice.Ty`: the integer types of
`Slice.intKindOk` and pointers; `QualType.slice?`), but for the result
of a definition that returns a structure in memory (`C.retInMem`;
`defRetMemOk` and `retMem`, Quake Q5 PR C1b-ii-b), which the slice
refuses until that PR's fourth part:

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
  `!`, `&&`, `||`, pointer arithmetic, subtraction and comparison as `node'` checks
  them (see it), the left operand's type for an assignment's right operand
  and result, the function type's parameter types for a call's arguments
  and its result type for the call, whose function type is compatible
  with the callee's declaration in the unit for a named callee, and is
  the pointee's, of at most `Slice.maxCallArgs` parameters, for a call
  through a function pointer (`calleeCompat`); a compound assignment converts by
  the conversions C17 6.5.16.2p3 makes (`compoundConv`);
* `__builtin_memcpy`'s pointers are pointers of the slice converted to
  `void *` and `const void *`, and its size a constant from 0 to 4096
  (`memcpyPtrOk`, `Slice.memcpyLen?`); `void *` and `const void *` are
  pointer types of the slice (`.ptr .void`, typed by `qIsPtr` like the
  others), and each operand must be both a `pointerToPointer` conversion
  node and of an unqualified pointer type to `void`, whatever the
  qualifiers of `void` (`qIsVoidPtr`; the frontend gives `void *` and
  `const void *`): a bare operand already of the parameter's type, which
  the frontend does not convert, has no such node and is refused (an
  explicit cast from another pointer type, `(void *)&dst`, supplies it), and a conversion to
  another pointer type has the node but not the type;
* an lvalue conversion, `&`, an assignment or an increment is applied to
  a designator (see `lvalue`), and at `bf := true` an lvalue conversion,
  an assignment, a compound assignment, a `++` or a `--` also to a
  bit-field designator (`bfLvalue`; `check` pins `bf := false`), subject
  to the node's other checks (a compound assignment or `++`/`--` computes
  in a type of the slice, so not in GCC's type of a field's width,
  `IntKind.bits`, nor in a floating type); a call
  is to a named function or through a pointer to a function (fn-ptr F3a);
* an expression used for its value has a value (a slice type, with the
  floats slice a floating type, or the structure value of `retMem`; not
  `void`), including the operand of a null pointer constant; a `void`
  expression has no value: a `void` `?:` has `void` operands, a `void`
  comma a `void` right operand;
* an initialisation names an object of the function and initialises a
  subobject that exists with a value of the subobject's type; every block
  names objects of the function;
* `return e` returns a value of the function's result type or, for a
  structure result returned in memory, its operand `e` is the lvalue
  conversion of a local, not volatile, of the result's structure type,
  whose value is the structure (`retMem`);
  `return;` occurs in a `void` function;
* every automatic object a statement names is in scope there: a
  parameter, or a local of an enclosing block (`stmtScoped`);
* the controlling expression of an `if`, `while`, `do` or `for` is
  scalar, and that of a `switch` has an integer type, of which every
  `case` value of the `switch` is a value (`caseRanges`); every `break`
  is inside a loop or `switch` of the function, and every `continue`
  inside a loop (`jumps`; C17 6.8.6.3p1, 6.8.6.2p1);
* each parameter and each local has the types `func` checks (see it),
  and their names are distinct; each local is an object of at most one
  block and no parameter is (so that the lowering's slots are each bound
  once);
* every global object the unit defines, or declares and uses, has a
  type of positive size (`checkAt`; C17 6.7.6.2p1:
  `int a[0]` is a constraint violation; the startup memory's blocks of
  the units' objects then have positive sizes).

Owner: lane A.
-/

namespace VerifiedCC.Frontend.Typed

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.Frontend.Slice (Ty QualType.slice? QualType.flt? QualType.object? isVoidTy callType)

/-! The slice view at the flag `vol` (`Slice.QualType.sliceAt? vol q`)
is written out below as its `match`, `match vol with | false =>
QualType.slice? q | true => Slice.QualType.sliceV? q`, so that at `vol :=
false` every equation of the definitions reduces to `QualType.slice? q` by
`simp`'s `match` reduction: the facts of `Typed` at `vol := false` are
those it had before the flag. (Not a macro or a definition: a macro of
this module would run while its tests elaborate, which the mutation
check refuses, and a definition would stand between the proofs' rewrites
and `slice?`.) -/

/-- The context of a function body: the target, the unit, and the types
of the function's objects. -/
structure Ctx where
  T : Target := Target.x86_64_linux
  P : Program
  vars : List LocalVar

/-- The type of the object `x` of the function. -/
def Ctx.varTy (X : Ctx) (x : String) : Option QualType := (X.vars.find? (·.name == x)).map (·.type)

/-- The slice type of an expression (with `vol`, volatile types too:
`Slice.QualType.sliceAt?`). -/
def tyOf (es : Array EnumInfo) (e : Expr) (vol : Bool := false) : Option Ty := (match vol with | false => QualType.slice? es e.ty | true => Slice.QualType.sliceV? es e.ty)

/-- `e` has the slice type `int`. -/
def isInt (es : Array EnumInfo) (e : Expr) (vol : Bool := false) : Bool := tyOf es e vol == some (.int .int)

/-- `e` has a slice pointer type to an object (to a slice type, or to a
structure or union) or to `void`, not to a function (C17 6.3.2.3p1 keeps
the two apart): pointer arithmetic, relational
comparisons and the conversions to object pointers and integers are of
object pointers only (fn-ptr F3a; a conversion between two function
pointers is `isFnPtrE`'s arm, fn-ptr F3b-i). A null pointer constant
converted to a function pointer, and a function pointer converted to
`_Bool`, have their own rules (C17 6.3.2.3p3, 6.3.1.2p1). -/
def isPtr (es : Array EnumInfo) (e : Expr) (vol : Bool := false) : Bool :=
  match tyOf es e vol with
  | some (.ptr (.fn _ _)) => false
  | some (.ptr _) => true
  | _ => false

/-- `e` has a slice pointer type to a function (`Slice.Ty.fn`, fn-ptr
F3a). -/
def isFnPtrE (es : Array EnumInfo) (e : Expr) (vol : Bool := false) : Bool := (tyOf es e vol).any Slice.Ty.isFnPtr

/-- `e` has a slice type (it has a value that is a scalar). -/
def isScalar (es : Array EnumInfo) (e : Expr) (vol : Bool := false) : Bool := (tyOf es e vol).isSome

def qIsInt (es : Array EnumInfo) (q : QualType) (vol : Bool := false) : Bool := (match vol with | false => QualType.slice? es q | true => Slice.QualType.sliceV? es q) == some (.int .int)

def qIsPtr (es : Array EnumInfo) (q : QualType) (vol : Bool := false) : Bool :=
  match (match vol with | false => QualType.slice? es q | true => Slice.QualType.sliceV? es q) with
  | some (.ptr (.fn _ _)) => false
  | some (.ptr _) => true
  | _ => false

/-- `q` is a slice pointer type to a function (fn-ptr F3a). -/
def qIsFnPtr (es : Array EnumInfo) (q : QualType) (vol : Bool := false) : Bool :=
  (match vol with | false => QualType.slice? es q | true => Slice.QualType.sliceV? es q).any Slice.Ty.isFnPtr

/-- `q` is an integer type of the slice. -/
def qIsIntTy (es : Array EnumInfo) (q : QualType) (vol : Bool := false) : Bool :=
  match (match vol with | false => QualType.slice? es q | true => Slice.QualType.sliceV? es q) with
  | some (.int _) => true
  | _ => false

/-- `e` has an integer type of the slice. -/
def isIntTy (es : Array EnumInfo) (e : Expr) (vol : Bool := false) : Bool := qIsIntTy es e.ty vol

/-- `q` is `_Bool` (with `vol`, a `volatile _Bool` too). -/
def qIsBool (es : Array EnumInfo) (q : QualType) (vol : Bool := false) : Bool := (match vol with | false => QualType.slice? es q | true => Slice.QualType.sliceV? es q) == some (.int .bool)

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
def rightOk (es : Array EnumInfo) (op : ArithOp) (a b : Expr) (vol : Bool := false) : Bool :=
  match op with
  | .shl | .shr => isIntTy es b vol
  | _ => tyOf es b vol == tyOf es a vol

/-- The right operand of a compound assignment `l op= r` computed in
`ct`: of type `ct`, except for a shift (`rightOk`). -/
def rightOkC (es : Array EnumInfo) (op : ArithOp) (r : Expr) (ct : QualType) (vol : Bool := false) : Bool :=
  match op with
  | .shl | .shr => isIntTy es r vol
  | _ => tyOf es r vol == (match vol with | false => QualType.slice? es ct | true => Slice.QualType.sliceV? es ct)

/-- An integer constant is a value of its integer type (C17 6.4.4.1p5:
the type of a constant is one that can represent it). -/
def constOk (es : Array EnumInfo) (ty : QualType) (v : Int) (vol : Bool := false) : Bool :=
  match (match vol with | false => QualType.slice? es ty | true => Slice.QualType.sliceV? es ty) with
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

/-- A parameter or result type of a function the slice has: a slice
type (`Slice.checkTy`; a pointer to a function included, since fn-ptr
F3b-i, whose value crosses the ABI boundary marked, `Sig.fnParams`,
`Sig.fnRet`). An enumerated type of the slice included, lowered as its
compatible integer type (docs/design/ENUMS.md E3-ii). -/
def sigTyOk (es : Array EnumInfo) (q : QualType) (vol : Bool := false) : Bool :=
  ((match vol with | false => QualType.slice? es q | true => Slice.QualType.sliceV? es q)).isSome

/-- A function type of `Typed`: not variadic and prototyped, its
parameters and result slice types (or `void`; floating ones too with
`floats`). A call is typed at `Slice.callType` (for a variadic type, its
parameters followed by the trailing arguments' types, not variadic), so
this, with `argList`, checks a variadic call's trailing argument types
at the flag (`node'`); and a definition is typed at the named-parameter
type (`Slice.namedType`) of the type it is entered at (`func`,
`Slice.defType`: its own type, or, for one without a prototype, its
result and declared parameter types), so a variadic definition is typed
at its named parameters. `Slice` checks more:
`Slice.checkFunType` accepts a variadic prototype, `Slice.checkVaArgs`
admits a floating trailing argument only as a `double` with the flag
(`Slice.checkVaArgTy`) and bounds the
argument count (as `callArity` here). `Slice.callType` always
has a prototype, even for a call through a type without one (whose
`callType` lists the arguments' promoted types), so the lowered call's
signature is always a prototype's; a call through a source type without
a prototype is a direct call of a definition of the unit, a direct
call with no arguments of a function the unit only declares, or, since
fn-ptr F3e, a call through a pointer whose arguments are pointers to
object types or to `void` (`Slice.unprotoCallOk`,
`Slice.unprotoIndirectOk`; the proofs' `CallTarget`, so that an external
call's source type `fty` is prototyped, or the call passes no argument,
or is such a call through a pointer, `call_reach`, and, for the last,
`call_sig_ptr` and `extSigOK_of_extCallOK_ptr`). For
an external call, C's check of it against the environment's
definition gives every lowered declaration the call's signature, or, for a
variadic declaration, a signature whose parameters are a prefix of the
call's and whose result is the call's
(`Proof.Common.extSigOK_of_extCallOK`, `Lc.DeclSigOK`). A variadic
definition is entered by `C.CallStep.internalVa`, which binds its named
parameters as `C.CallStep.internal` binds a definition's and lays out
the rest. -/
def funTypeOk (es : Array EnumInfo) (f : FunType) : (floats : Bool := false) → (vol : Bool := false) → Bool
  | false, vo => !f.variadic && f.prototyped && f.params.all (sigTyOk es · vo) && (sigTyOk es f.ret vo || isVoidTy f.ret)
  -- With `floats`, also floating parameters and results (`flt?`).
  | true, vo => !f.variadic && f.prototyped &&
    f.params.all (fun q => sigTyOk es q vo || (QualType.flt? q).isSome) &&
    (sigTyOk es f.ret vo || (QualType.flt? f.ret).isSome || isVoidTy f.ret)

/-- The type of a definition `f` whose structure result is returned in
memory (`C.retInMem`, psABI §3.2.3; Quake Q5 PR C1b-ii-b): its declared
type `f.type` (the composite type of the unit's declarations of `f`,
which has a prototype if one of them does, C17 6.2.7p3–4, 6.7.6.3p15,
even for a K&R definition) has a prototype and is not variadic (the type
`func` checks otherwise,
`Slice.namedType (Slice.defType f b)`, is prototyped and not variadic for
every definition), its parameters those `funTypeOk` admits. Only a definition's type (`func`); a call through
such a type is typed only at statement position, at `mem` (`memStmt`),
and stays outside the expression typing (`funTypeOk`, `node'`). -/
def defRetMemOk (T : Target) (P : Program) (f : FunctionDecl) (b : FunctionBody) :
    (floats : Bool := false) → (vol : Bool := false) → Bool
  | false, vo => C.retInMem T P.composites P.enums f.type.ret.ty && f.type.prototyped && !f.type.variadic &&
    (Slice.defType f b).params.all (sigTyOk P.enums · vo)
  | true, vo => C.retInMem T P.composites P.enums f.type.ret.ty && f.type.prototyped && !f.type.variadic &&
    (Slice.defType f b).params.all (fun q => sigTyOk P.enums q vo || (QualType.flt? q).isSome)

/-- A call passes as many arguments as the type it passes them as has
parameters (`Slice.callType`: for a variadic type, at least its named
parameters' number), and a call through a variadic type at most
`Slice.maxCallArgs` of class INTEGER and `Slice.maxSseArgs` of class
SSE (`Slice.checkVaArgs`; `Bounds.checkNode` bounds the others at the
call's type, a call without a prototype at `Slice.callType`, its
arguments' types). No argument past the type's parameters (a variadic
call's trailing ones, a call's without a prototype) is of an enumerated
type: it would have no variadic class (`C.vaClass`); the frontend applies
the default argument promotions to every such argument (C17 6.5.2.2p6,
p7), which give an enumerated one its compatible integer type or `int`
(`Slice.checkVaArgs`, `Slice.checkUnprotoArgs`). -/
def callArity (fty : FunType) (args : Array Expr) : Bool :=
  args.size == (callType fty args).params.length &&
    (!fty.variadic || decide (Slice.intCount (callType fty args).params ≤ Slice.maxCallArgs) &&
      decide (Slice.sseCount (callType fty args).params ≤ Slice.maxSseArgs)) &&
    (args.toList.drop fty.params.length).all (fun a => !Slice.CType.enumVal a.ty.ty)

/-- The result type of a function type, as an expression's: the call has
it. -/
def retMatches (es : Array EnumInfo) (f : FunType) (ty : QualType) : (floats : Bool := false) → (vol : Bool := false) → Bool
  | false, vo => (match vo with | false => QualType.slice? es f.ret | true => Slice.QualType.sliceV? es f.ret) == (match vo with | false => QualType.slice? es ty | true => Slice.QualType.sliceV? es ty) && isVoidTy f.ret == isVoidTy ty
  | true, vo => (match vo with | false => QualType.slice? es f.ret | true => Slice.QualType.sliceV? es f.ret) == (match vo with | false => QualType.slice? es ty | true => Slice.QualType.sliceV? es ty) && QualType.flt? f.ret == QualType.flt? ty &&
      isVoidTy f.ret == isVoidTy ty

/-- The slice type of a pointer to the function type `fty`, if it is a
pointer to a function of the slice (`Slice.Ty.fn`; a variadic one too
since fn-ptr F3d). -/
def fnPtrTo (es : Array EnumInfo) (fty : FunType) : Option Slice.Ty :=
  match Slice.CType.sliceV? es (.pointer (.mk (.function fty) {} none)) with
  | some (.ptr (.fn r ps)) => some (.ptr (.fn r ps))
  | _ => none

/-- The function type a call is made through is compatible with the
callee's declaration in the unit (C17 6.5.2.2p2: the arguments agree
with the parameters of the called function's prototype; 6.5.2.2p9: a
call through a type not compatible with the function's is undefined;
6.7.6.3p15: function type compatibility), within the unit
(`C.funCompatIn` with `C.EnumCmp.within`, as `C.Linked.CompatTy` compares
a unit's types with themselves: a structure or union only with itself,
an enumerated type with itself and with its compatible integer type,
6.7.2.2p4, so `unsigned f(enum E)` and `unsigned f(unsigned)` for an
`E` compatible with `unsigned int`; docs/design/ENUMS.md E3-ii). The
frontend calls through the type of the function designator, which is
compatible with its declaration's, so this holds of its output. It relates the function
types: the lowering gives a direct call `sigOf?` of its call type
(`Slice.callType`), which is the declaration's signature for a
non-variadic prototyped type and extends its parameters, with the same
result, for a variadic one or one without a prototype (by the
arguments' promoted types: for a direct call of a static K&R definition
`f(3)`, `fty.params` is empty and the call type has one `int`
parameter, which the definition's entry type, `Slice.defType`,
matches). -/
def calleeCompat (X : Ctx) (fty : FunType) : Expr → Bool
  | .mk (.conv .functionDecay (.mk (.var (.global f none)) _ _ _) _ _ _) _ _ _ =>
    match X.P.functions.toList.find? (·.symbol == f) with
    | some d => C.funCompatIn (· == ·) (C.EnumCmp.within X.P.enums) d.type fty
    | none => false
  -- A call through a pointer to a function (fn-ptr F3a): the call's type
  -- is the pointee's (`fnPtrTo`), which the frontend calls through, with
  -- at most `Slice.maxCallArgs` (22) parameters in all, the slice's bound
  -- on a call's arguments; `Bounds` caps every call's type at 22 INTEGER
  -- and 8 SSE parameters counted apart (`Bounds.maxParams`). The equality is of the slice types
  -- (`Slice.Ty`), which drop qualifiers (`QualType.slice?` forgets the
  -- slice's: `F` and `F const` project alike, as do `int (*)(const int
  -- *)` and `int (*)(int *)`); the exact pointee signature, up to the
  -- frontend's type erasure, is the frontend judgement's (its `CallOK`,
  -- C17 6.5.2.2p9, 6.7.3p10, 6.7.6.3p15), which `WellTyped` gives.
  -- Since fn-ptr F3c, at most `Slice.maxSseArgs` (8) of them of class
  -- SSE (`float`, `double`), as `Slice.checkCallee` and `Bounds` bound.
  -- Since fn-ptr F3d the pointee may be variadic (`Slice.TyList.va`, so
  -- the equality tells a variadic type from a non-variadic one); these
  -- bound its named parameters, and `callArity` the call's arguments at
  -- `Slice.callType`, as for a direct variadic call.
  | fn => (fnPtrTo X.P.enums fty).isSome && Slice.QualType.sliceP? X.P.enums fn.ty == fnPtrTo X.P.enums fty &&
      decide (fty.params.length ≤ Slice.maxCallArgs) && decide (Slice.sseCount fty.params ≤ Slice.maxSseArgs)

/-- The member `i` of the structure or union `c` of the unit exists, at
an offset below `2 ^ 62` (the lowering adds it to the address of the
structure as a 64-bit offset; `Slice.checkComps` rejects a larger one,
an implementation limit as `Bounds`'s bound of objects). -/
def memberOk (X : Ctx) (c i : Nat) : Bool :=
  match C.memberOf X.P.composites c i with
  | some mb => decide (mb.offset < 2 ^ 62)
  | none => false

/-- The bit-field member `i` of the structure or union `c` of the unit,
designated at type `ty` (bit-fields PR BF-3, `bf := true`; the C rules
`C.Red.bfLoad`, `bfAssign`, `bfCompound`, `bfIncDec`): a member with a
`BitFieldLayout` whose declared type is an integer type of the slice
(`Slice.intKindOk`; not `_Bool`, not enumerated, not 128-bit) whose
integer kind is the designator's (`ty.ty`; qualifiers are not
compared), of positive width at most the type's, signed
as the type is (the frontend's layout for an integer type: a plain
`int` bit-field is signed, docs/C-SEMANTICS.md, *Bit-fields*), whose
bytes (`C.bfCoverOff`, `C.bfCoverLen`) are at most eight and lie within
the structure or union (`C.compSize`), at an offset below `2 ^ 62` (as
`memberOk`). -/
def bfMemberOk (X : Ctx) (c i : Nat) (ty : QualType) : Bool :=
  match C.memberOf X.P.composites c i, C.compSize X.P.composites c with
  | some mb, some sz =>
    match mb.bitField, mb.type.ty with
    | some bf, .int k => ty.ty == .int k && Slice.intKindOk k && k != .bool && decide (0 < bf.width) &&
        decide (bf.width ≤ X.T.intWidth k) && bf.signed == X.T.isSigned k && decide (C.bfCoverLen bf ≤ 8) &&
        decide (C.bfCoverOff bf + C.bfCoverLen bf ≤ sz) && decide (mb.offset < 2 ^ 62)
    | _, _ => false
  | _, _ => false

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
has an integer type of the slice, so that the lowering has its type, and
the store is not volatile (`Slice.sliceQuals`; a store to a `const` one
is undefined, docs/C-SEMANTICS.md, *Builtins*). -/
def ovfTargetOk (es : Array EnumInfo) (args : List Expr) : Bool :=
  match C.ovfTarget args with
  | some (k, pq) => QualType.slice? es pq == some (.int k)
  | none => false

/-- `q` is an unqualified pointer to `void`, `const` or not: the type of
the pointer operands and the result of `__builtin_memcpy` (lean-c-frontend
`docs/AST.md`, *Builtins*). -/
def qIsVoidPtr (q : QualType) : Bool := q.quals.isNone && VerifiedCC.C.fromVoidPtr q.ty

/-! ### The variably modified views (`vla := true`)

The typing facts of the VLA statements and nodes and of pointers to
variable length arrays, with the flag `vla` (docs/design/VLA.md, section
3.1, *`Typed` and `Scoped`*). The language the compiler accepts is
`vla := false` (`check`) until the VLA lift: the progress proof
(`C.progress` under `UnitsAt`) and the lowering's simulation
(`not_typed_of`) rest on `Typed` refusing the VLA statements. With the
flag, a value's type is its variably modified view
(`Slice.QualType.vmSlice?`, equal to `QualType.slice?` on every other
type), so that the two views of a parameter, `int (*)[*]` in the
signature and `int (*)[n]` in the body, agree, the bound erased (C17
6.7.6.2p6, 6.7.6.3p15). -/

/-- The slice type of an expression, with the variably modified views. -/
def vtyOf (es : Array EnumInfo) (e : Expr) : Option Ty := Slice.QualType.vmSlice? es e.ty

/-- `e` has a pointer type of the slice, with the variably modified views. -/
def isVPtr (es : Array EnumInfo) (e : Expr) : Bool :=
  match vtyOf es e with
  | some (.ptr _) => true
  | _ => false

/-- A pointer operand of `__builtin_memcpy`: a conversion to `void *` or
`const void *`, as the frontend gives every one, of a pointer of the
slice at the strict views (`isPtr` at `vol := false`, or `isVPtr`: not a
pointer to a volatile object, whatever the flag `vol`). -/
def memcpyPtrOk (es : Array EnumInfo) : Expr → Bool
  | .mk (.conv .pointerToPointer e ..) ty _ _ => qIsVoidPtr ty && (isPtr es e || isVPtr es e)
  | _ => false

/-- `q` is a pointer type of the slice, with the variably modified views. -/
def qIsVPtr (es : Array EnumInfo) (q : QualType) : Bool :=
  match Slice.QualType.vmSlice? es q with
  | some (.ptr _) => true
  | _ => false

/-- `q` is `size_t` on the target `T` (the type of a hidden bound object,
of a canonical size and of a stride). -/
def qIsSizeT (es : Array EnumInfo) (T : Target) (q : QualType) : Bool :=
  -- An integer type itself, not an enumerated one compatible with it
  -- (docs/design/ENUMS.md E3-i): `C.Red.vlaBoundL` matches the hidden
  -- bound object's raw type; a canonical size or stride of raw `size_t`
  -- (C17 6.5.3.4p5) is a typing invariant (`C.Red.vlaSizeof` returns its
  -- operand's value whatever its type).
  (q.ty matches .int _) && QualType.slice? es q == some (.int T.sizeT)

/-- The object a declarator's bound is stored in (`Stmt.vlaBound`'s
target, `C.Step.vlaBoundV`, and a type name's, `Expr.vlaBoundExpr`'s,
`C.Red.vlaBoundL`): of type `size_t` (`qIsSizeT`), at exactly the
alignment of its access (`C.accessOf`; an over-aligned object is refused
too). The frontend gives the bound objects it synthesises,
`__vla_bound.N`, that alignment; an object of another one (for instance
a reserved-name `__vla_bound_x` declared with `_Alignas`, C17 7.1.3) is
refused here, so that the store into a live object allocated at this
layout does not fail on its alignment. The two forms would fail
differently: `C.Step.vlaBoundV` has no rule for a failed store (the
statement is stuck, not undefined), while `C.Red.vlaBoundL` has no
reduction and its node, a redex of the slice, goes to `.wrong` by
`C.Step.exprUB`. Its size is `size_t`'s by its type. -/
def boundObjOk (X : Ctx) (v : LocalVar) : Bool :=
  qIsSizeT X.P.enums X.T v.type && (C.accessOf X.T X.P.enums v.type).any fun ca => v.align == ca.2

/-- `q` is a promoted integer type (C17 6.3.1.1p2): `int`, `long`, `long
long` or their unsigned types, the type of a VLA bound expression. -/
def qIsPromoted (es : Array EnumInfo) (q : QualType) : Bool :=
  match QualType.slice? es q with
  | some (.int k) => k == .int || k == .uint || k == .long || k == .ulong || k == .llong || k == .ullong
  | _ => false

/-- The value type of an expression, with the variably modified views
and the floating types (`sameVal`, at `vmSlice?`). -/
def sameValV (es : Array EnumInfo) (a b : QualType) : Bool :=
  Slice.QualType.vmSlice? es a == Slice.QualType.vmSlice? es b && QualType.flt? a == QualType.flt? b

/-- `funTypeOk`, at either flag `floats`, with the variably modified
views of the parameters. -/
def funTypeOkV (es : Array EnumInfo) (f : FunType) (floats : Bool) : Bool :=
  !f.variadic && f.prototyped &&
    f.params.all (fun q => (Slice.QualType.vmSlice? es q).isSome || floats && (QualType.flt? q).isSome) &&
    ((QualType.slice? es f.ret).isSome || floats && (QualType.flt? f.ret).isSome || isVoidTy f.ret)

/-! ### The floats slice (`floats := true`)

The typing facts of the floats slice (docs/design/FLOATS.md, *Status
(floats PR 3b-1)*), which `node'` does not have: `nodeF`, beside it, with
`floats`. A floating type is not a `Ty` (`Slice.QualType.flt?`). -/

/-- The floating type of an expression (`float` or `double`). -/
def fltOf (e : Expr) : Option FloatKind := QualType.flt? e.ty

/-- `e` has a floating type of the floats slice. -/
def isFlt (e : Expr) : Bool := (fltOf e).isSome

/-- The floating arithmetic of kind `k` is in the floating type `τ` (its
format, `C.arithFltOf`). -/
def fltArithOk (k : ArithKind) : Option FloatKind → Bool
  | some .float => k == .float
  | some .double => k == .double
  | _ => false

/-- The floating comparison of kind `k` is in the floating type `τ`
(`C.cmpFltOf`). -/
def fltCmpOk (k : CmpKind) : Option FloatKind → Bool
  | some .float => k == .float
  | some .double => k == .double
  | _ => false

/-- A floating constant's bit pattern is of its type's format
(`C.fltConst`). -/
def fltConstOk (ty : QualType) : FloatBits → Bool
  | .binary32 _ => QualType.flt? ty == some .float
  | .binary64 _ => QualType.flt? ty == some .double
  | _ => false

/-- The value type of an expression, with `floats`: the same slice type,
or the same floating type. -/
def sameVal (es : Array EnumInfo) (a b : QualType) (vol : Bool := false) : Bool :=
  (match vol with | false => QualType.slice? es a | true => Slice.QualType.sliceV? es a) == (match vol with | false => QualType.slice? es b | true => Slice.QualType.sliceV? es b) && QualType.flt? a == QualType.flt? b

/-! ### Atomic operations (milestone 9, docs/design/ATOMICS.md, A5-2)

At `atom := true` the value forms of the atomic operations on a scalar
object are typed (`node'`); `check` keeps `atom := false` until A6. -/

/-- The non-atomic type of an atomic object's type, with its
qualifiers (C17 6.2.5p27: `_Atomic T` has `T`'s values). -/
def atomBase (q : QualType) : QualType := .mk q.ty.nonAtomic q.quals q.written

/-- The type an initialisation stores a subobject of type `q` at: at
`atom := true`, an `_Atomic` subobject's non-atomic type (C17 7.17.2.1p2:
initialisation is not an atomic operation; `C.initStore` stores at the
atomic type's chunk, its base's). -/
def atomView (atom : Bool) (q : QualType) : QualType := if atom then atomBase q else q

/-- The slice type of the object `obj` of an atomic operation: its
non-atomic type's, an integer or pointer type of the slice
(`QualType.slice?`, whose qualifiers are not `volatile`), not an
enumerated type (admitting one is A5-4's, docs/design/ATOMICS.md), and the
object lock-free on the target (`C.atomicAccessNV`, as `C.AtomicStep`
reads and writes it). -/
def atomTyOf (X : Ctx) (obj : Expr) : Option Ty :=
  if (C.atomicAccessNV X.T X.P.enums obj.ty).isSome && !(obj.ty.ty.nonAtomic matches .enum _) then
    match QualType.slice? X.P.enums (atomBase obj.ty) with
    | some (.int k) => some (.int k)
    | some (.ptr t) => some (.ptr t)
    | _ => none
  else none

/-- The integer read-modify-writes the lowering has a locked instruction
for (C17 6.5.16.2p3, 7.17.7.5): `+ - & | ^`. -/
def atomArithOp : ArithOp → Bool
  | .add | .sub | .bitAnd | .bitOr | .bitXor => true
  | _ => false

/-- The conversions of an atomic integer read-modify-write (lean-c-frontend
docs/AST.md, *Atomic operations*): into the computation type as a compound
assignment's (`compoundConv`), or as if by assignment (the fetch builtins,
computed in the unsigned type of the object's promoted type), and back as
if by assignment. Integer conversions only: never `toBool`. -/
def atomConv (toCompute fromCompute : ConvKind) : Bool :=
  (toCompute == .usualArith || toCompute == .intPromotion || toCompute == .assign) && fromCompute == .assign

/-- The computation type `ct` of an atomic read-modify-write on an
object of type `q` is at least as wide (the integer promotions, or the
fetch builtins' unsigned type of the promoted type), so that the locked
operation, which wraps at the object's width, is C's operation converted
back. -/
def atomWidthOk (X : Ctx) (q ct : QualType) : Bool :=
  match C.scalarSize X.T X.P.enums q.ty.nonAtomic, C.scalarSize X.T X.P.enums ct.ty with
  | some a, some b => decide (a ≤ b)
  | _, _ => false

/-- With `floats`, the node is one of the floats slice's (`nodeF`): a
floating constant, or a node with a floating type or a floating operand
of its own (not its operands' operands). `nodeF` and `node'` admit no
node in common, and `node'` none of these but a cast to `void`, so
`expr` takes the one the node is for (and checks each operand once). -/
def fltNode (ty : QualType) : ExprNode → Bool
  | .floatConst _ => true
  | .conv .toVoid _ _ _ _ => false
  | .conv _ e _ _ _ => isFlt e || (QualType.flt? ty).isSome
  | .unary _ _ e | .logNot e => isFlt e
  | .arith _ _ a _ _ | .cmp _ _ a _ _ => isFlt a
  | .logAnd a b | .logOr a b => isFlt a || isFlt b
  | .cond c _ _ => isFlt c || (QualType.flt? ty).isSome
  | .comma _ _ => (QualType.flt? ty).isSome
  | .assign l _ => isFlt l
  | .compoundAssign _ _ _ _ ct _ _ _ => (QualType.flt? ct).isSome
  | .incDec _ _ l _ _ _ => isFlt l
  | .vaArg _ => (QualType.flt? ty).isSome
  | _ => false

mutual
/-- The typing facts of an expression (the node at its type). With
`floats`, those of the floats slice (`nodeF`) for its nodes
(`fltNode`). -/
def expr (X : Ctx) : Expr → (floats : Bool := false) → (vla : Bool := false) → (vol : Bool := false) → (atom : Bool := false) → (bf : Bool := false) → Bool
  | .mk node ty _ _, false, vl, vo, atom, bf => node' X ty node false vl vo atom bf
  | .mk node ty _ _, true, vl, vo, atom, bf => if fltNode ty node then nodeF X ty node vl vo atom bf else node' X ty node true vl vo atom bf

/-- The typing facts of the floats slice, for its floating operands and
results (`floats := true`; their operands are checked with `floats`):
- a floating constant has a bit pattern of its type's format;
- an lvalue conversion, assignment, `-`, `+ - * /` and `++`/`--` are
  in the floating type of their operand (`C.Red.fneg`, `farith`,
  `fincDec`), comparisons have floating operands of one type and an
  `int` result (`cmpFlt`);
- conversions between an integer type of the slice and a floating type,
  and between floating types, are of the kinds the semantics has
  (`Slice.fltConvOk`, `C.Conv.intToFlt`, `fltToInt`, `fltToFlt`), and a
  floating value converts to `_Bool` by `toBool`;
- `!`, `&&`, `||` and the condition of `?:` take a floating scalar too,
  and `?:` and `,` may have a floating type;
- a compound assignment computed in a floating type (`fcompound`):
  `+ - * /`, an integer (not `_Bool`) or floating lvalue, a right
  operand of the computation type, the conversions to it and back by
  the usual arithmetic conversions and as if by assignment, and the
  lvalue's type. -/
def nodeF (X : Ctx) (ty : QualType) : ExprNode → (vla : Bool := false) → (vol : Bool := false) → (atom : Bool := false) → (bf : Bool := false) → Bool
  | .floatConst v, _, _, _, _ => fltConstOk ty v
  | .conv .lvalue e _ _ _, vl, vo, atom, bf => lvalue X e true vl vo atom bf && isFlt e && QualType.flt? ty == fltOf e
  | .conv .toBool e _ _ _, vl, vo, atom, bf => expr X e true vl vo atom bf && isFlt e && qIsBool X.P.enums ty vo
  | .conv k e _ _ _, vl, vo, atom, bf => expr X e true vl vo atom bf && Slice.fltConvOk X.P.enums k e.ty ty
  | .unary .neg k e, vl, vo, atom, bf => expr X e true vl vo atom bf && isFlt e && fltArithOk k (fltOf e) && QualType.flt? ty == fltOf e
  | .logNot e, vl, vo, atom, bf => expr X e true vl vo atom bf && isFlt e && qIsInt X.P.enums ty vo
  | .arith op k a b _, vl, vo, atom, bf => Slice.fltOp op && fltArithOk k (fltOf a) && expr X a true vl vo atom bf && expr X b true vl vo atom bf &&
      isFlt a && fltOf b == fltOf a && QualType.flt? ty == fltOf a
  | .cmp _ k a b _, vl, vo, atom, bf => fltCmpOk k (fltOf a) && expr X a true vl vo atom bf && expr X b true vl vo atom bf &&
      isFlt a && fltOf b == fltOf a && qIsInt X.P.enums ty vo
  | .logAnd a b, vl, vo, atom, bf | .logOr a b, vl, vo, atom, bf => expr X a true vl vo atom bf && expr X b true vl vo atom bf && (isScalar X.P.enums a vo || isFlt a) &&
      (isScalar X.P.enums b vo || isFlt b) && qIsInt X.P.enums ty vo
  | .cond c a b, vl, vo, atom, bf => expr X c true vl vo atom bf && (isScalar X.P.enums c vo || isFlt c) && expr X a true vl vo atom bf && expr X b true vl vo atom bf &&
      (isVoidTy ty && isVoidTy a.ty && isVoidTy b.ty ||
        ((match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty)).isSome && tyOf X.P.enums a vo == (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) && tyOf X.P.enums b vo == (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) ||
        (QualType.flt? ty).isSome && fltOf a == QualType.flt? ty && fltOf b == QualType.flt? ty)
  | .comma a b, vl, vo, atom, bf => expr X a true vl vo atom bf && expr X b true vl vo atom bf && (QualType.flt? ty).isSome && fltOf b == QualType.flt? ty
  | .assign l r, vl, vo, atom, bf => lvalue X l true vl vo atom bf && isFlt l && expr X r true vl vo atom bf && fltOf r == fltOf l && QualType.flt? ty == fltOf l
  | .compoundAssign op k l r ct c₁ c₂ _, vl, vo, atom, bf => Slice.fltOp op && fltArithOk k (QualType.flt? ct) &&
      lvalue X l true vl vo atom bf && (isIntTy X.P.enums l && !qIsBool X.P.enums l.ty || isFlt l) && expr X r true vl vo atom bf &&
      fltOf r == QualType.flt? ct && sameVal X.P.enums ty l.ty vo && c₁ == .usualArith && c₂ == .assign
  | .incDec _ _ l k ct _, vl, vo, atom, bf => lvalue X l true vl vo atom bf && isFlt l && QualType.flt? ct == fltOf l &&
      fltArithOk k (fltOf l) && QualType.flt? ty == fltOf l
  -- `va_arg(ap, double)` (`C.Red.vaArgSse`, `C.Red.vaArgSseOvf`): its
  -- operand a pointer of the slice (`Slice.checkVaUses` restricts it).
  | .vaArg e, vl, vo, atom, bf => expr X e true vl vo atom bf && isPtr X.P.enums e vo && QualType.flt? ty == some .double
  | _, _, _, _, _ => false

def node' (X : Ctx) (ty : QualType) : ExprNode → (floats : Bool := false) → (vla : Bool := false) → (vol : Bool := false) → (atom : Bool := false) → (bf : Bool := false) → Bool
  | .intConst v, _, _, vo, _, _ => qIsIntTy X.P.enums ty vo && constOk X.P.enums ty v vo
  -- `sizeof` and `_Alignof` of a type that is not a variable length array:
  -- integer constants (C17 6.5.3.4p2, p3), of type `size_t`.
  | .sizeofType _ v _, _, _, vo, _, _ | .alignofType _ v _, _, _, vo, _, _ => qIsIntTy X.P.enums ty vo && constOk X.P.enums ty v vo
  | .conv .lvalue e _ _ _, fl, false, vo, atom, false => lvalue X e fl false vo atom false && isScalar X.P.enums e vo && (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == tyOf X.P.enums e vo
  | .conv .lvalue e _ _ _, fl, false, vo, atom, true => (lvalue X e fl false vo atom true || bfLvalue X e fl false vo atom) && isScalar X.P.enums e vo && (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == tyOf X.P.enums e vo
  -- With `vla`, the variably modified views (`vtyOf`), here and below:
  -- a pointer to a variable length array is a value (`int (*p)[n]`).
  | .conv .lvalue e _ _ _, fl, true, vo, atom, false => lvalue X e fl true vo atom false && (vtyOf X.P.enums e).isSome && Slice.QualType.vmSlice? X.P.enums ty == vtyOf X.P.enums e
  | .conv .lvalue e _ _ _, fl, true, vo, atom, true => (lvalue X e fl true vo atom true || bfLvalue X e fl true vo atom) && (vtyOf X.P.enums e).isSome && Slice.QualType.vmSlice? X.P.enums ty == vtyOf X.P.enums e
  | .conv .arrayDecay e _ _ _, fl, false, vo, atom, bf => lvalue X e fl false vo atom bf && qIsPtr X.P.enums ty vo
  -- The decay of a variable length array, to a pointer to its first
  -- element, a fixed row or a run-time one (C17 6.3.2.1p3).
  | .conv .arrayDecay e _ _ _, fl, true, vo, atom, bf => lvalue X e fl true vo atom bf && qIsVPtr X.P.enums ty
  -- A function designator's decay (C17 6.3.2.1p4; fn-ptr F3a): a
  -- function the unit declares, or `*p` of a pointer to a function, to a
  -- pointer to its type, a pointer to a function of the slice. (Not with
  -- `vla` until the VLA lift.)
  | .conv .functionDecay e _ _ _, fl, false, vo, atom, bf => lvalue X e fl false vo atom bf && fnDesignator e &&
      qIsFnPtr X.P.enums ty vo && (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == (match vo with | false => Slice.CType.slice? X.P.enums (.pointer e.ty) | true => Slice.CType.sliceV? X.P.enums (.pointer e.ty))
  | .conv .toVoid e _ _ _, fl, vl, vo, atom, bf => expr X e fl vl vo atom bf && isVoidTy ty
  -- A null pointer constant is an integer constant expression or such an
  -- expression cast to `void *` (C17 6.3.2.3p3), never a `void`
  -- expression, whose nonexistent value shall not be used (6.3.2.2p1).
  | .conv .nullToPointer e _ _ _, fl, false, vo, atom, bf => expr X e fl false vo atom bf && isScalar X.P.enums e vo && (qIsPtr X.P.enums ty vo || qIsFnPtr X.P.enums ty vo)
  | .conv .nullToPointer e _ _ _, fl, true, vo, atom, bf => expr X e fl true vo atom bf && isScalar X.P.enums e vo && qIsVPtr X.P.enums ty
  -- To a pointer of the slice (`void *` and `const void *` included,
  -- `qIsPtr`), or to an unqualified pointer to `void` of any qualifiers
  -- (`qIsVoidPtr`, the operands of `__builtin_memcpy`).
  -- Or between two pointers to functions (C17 6.3.2.3p8, fn-ptr F3b-i).
  -- Not of or to a pointer to an object with a volatile part other than
  -- a pointer to volatile (`Slice.volPtrTy`, #1190 (a); c-2c:
  -- `Slice.volPointee`).
  -- Not implicitly between pointers to types compatible only through an
  -- enumerated type (`Slice.enumPtrCompat`: the semantics' conversion
  -- compares pointee types without the enum table).
  | .conv .pointerToPointer e cst _ _, fl, false, vo, atom, bf => expr X e fl false vo atom bf && (cst || !Slice.enumPtrCompat e.ty ty) &&
      (isPtr X.P.enums e vo && (qIsPtr X.P.enums ty vo || qIsVoidPtr ty) || isFnPtrE X.P.enums e vo && qIsFnPtr X.P.enums ty vo) &&
      (!Slice.volPointee e.ty || vo && Slice.volPtrTy e.ty) && (!Slice.volPointee ty || vo && Slice.volPtrTy ty)
  | .conv .pointerToPointer e cst _ _, fl, true, vo, atom, bf => expr X e fl true vo atom bf && (cst || !Slice.enumPtrCompat e.ty ty) && isVPtr X.P.enums e && (qIsVPtr X.P.enums ty || qIsVoidPtr ty && !Slice.volPointee ty)
  -- A scalar to `_Bool` (C17 6.3.1.2).
  | .conv .toBool e _ _ _, fl, vl, vo, atom, bf => expr X e fl vl vo atom bf && isScalar X.P.enums e vo && qIsBool X.P.enums ty vo
  -- A pointer to an object type of the slice to an integer type other
  -- than `_Bool` (C17 6.3.2.3p6), and an integer to such a pointer
  -- (6.3.2.3p5); `Slice.ptrToIntConv`, `Slice.intToPtrConv`.
  | .conv .pointerToInt e _ _ _, fl, vl, vo, atom, bf => expr X e fl vl vo atom bf && isPtr X.P.enums e vo && (qIsIntTy X.P.enums ty vo && !qIsBool X.P.enums ty vo) &&
      !Slice.volPointee e.ty
  | .conv .intToPointer e _ _ _, fl, vl, vo, atom, bf => expr X e fl vl vo atom bf && isIntTy X.P.enums e vo && qIsPtr X.P.enums ty vo
  -- Between integer types, never to `_Bool` (whose conversion is
  -- `toBool`, not `convInt`'s truncation by the lowering's `convTo`); or
  -- a cast of a pointer to its own type (`Slice.identityPtrCast`, #808:
  -- `C.Conv.castPtr`, the value unchanged), both pointers at the flag (at
  -- `vol := false`, no pointer to volatile, #1190 (a)).
  -- (Split on `vla`, so that the equation at `vla := false` keeps only
  -- the conditions of the arms above at `false`.)
  | .conv k e _ _ _, fl, false, vo, atom, bf => intConv k && expr X e fl false vo atom bf &&
      ((isIntTy X.P.enums e vo && (qIsIntTy X.P.enums ty vo && !qIsBool X.P.enums ty vo)) ||
        (Slice.identityPtrCast X.P.enums k e.ty ty && isPtr X.P.enums e vo && qIsPtr X.P.enums ty vo))
  | .conv k e _ _ _, fl, true, vo, atom, bf => intConv k && expr X e fl true vo atom bf &&
      ((isIntTy X.P.enums e vo && (qIsIntTy X.P.enums ty vo && !qIsBool X.P.enums ty vo)) ||
        (Slice.identityPtrCast X.P.enums k e.ty ty && isPtr X.P.enums e vo && qIsPtr X.P.enums ty vo))
  | .unary _ k e, fl, vl, vo, atom, bf => arithOk k (tyOf X.P.enums e vo) && expr X e fl vl vo atom bf && isIntTy X.P.enums e vo && (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == tyOf X.P.enums e vo
  | .logNot e, fl, vl, vo, atom, bf => expr X e fl vl vo atom bf && isScalar X.P.enums e vo && qIsInt X.P.enums ty vo
  | .arith op k a b _, fl, vl, vo, atom, bf => arithOk k (tyOf X.P.enums a vo) && expr X a fl vl vo atom bf && expr X b fl vl vo atom bf && isIntTy X.P.enums a vo && rightOk X.P.enums op a b vo &&
      (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == tyOf X.P.enums a vo
  -- Pointers to functions compare for equality only (C17 6.5.9p2;
  -- 6.5.8p2 asks object types for the relational operators).
  | .cmp op .pointer a b _, fl, false, vo, atom, bf => expr X a fl false vo atom bf && expr X b fl false vo atom bf &&
      (isPtr X.P.enums a vo && isPtr X.P.enums b vo || (op == .eq || op == .ne) && isFnPtrE X.P.enums a vo && isFnPtrE X.P.enums b vo) && qIsInt X.P.enums ty vo
  | .cmp _ .pointer a b _, fl, true, vo, atom, bf => expr X a fl true vo atom bf && expr X b fl true vo atom bf && isVPtr X.P.enums a && isVPtr X.P.enums b && qIsInt X.P.enums ty vo
  | .cmp _ k a b _, fl, false, vo, atom, bf => cmpOk k (tyOf X.P.enums a vo) && expr X a fl false vo atom bf && expr X b fl false vo atom bf &&
      isIntTy X.P.enums a vo && tyOf X.P.enums b vo == tyOf X.P.enums a vo && qIsInt X.P.enums ty vo
  | .cmp _ k a b _, fl, true, vo, atom, bf => cmpOk k (tyOf X.P.enums a vo) && expr X a fl true vo atom bf && expr X b fl true vo atom bf &&
      isIntTy X.P.enums a vo && tyOf X.P.enums b vo == tyOf X.P.enums a vo && qIsInt X.P.enums ty vo
  -- A positive element size: an index of 64 bits that does not fit
  -- `ptrdiff_t` then moves the pointer out of every object (C17 6.5.6p8).
  | .ptrAdd p i sz _, fl, vl, vo, atom, bf => expr X p fl vl vo atom bf && expr X i fl vl vo atom bf && isPtr X.P.enums p vo && isIntTy X.P.enums i vo && qIsPtr X.P.enums ty vo && decide (0 < sz)
  -- Pointer subtraction (C17 6.5.6p9): two pointers of the slice, the
  -- result `ptrdiff_t` (`long` on x86-64, the lowering's `Sty.offset`), a
  -- positive element size below `2 ^ 63` (`Slice.ptrDiffScaleOk`, which
  -- selection's `ptrDiff` rule needs).
  | .ptrDiff a b sz, fl, vl, vo, atom, bf => (ty.ty matches .int _) && expr X a fl vl vo atom bf && expr X b fl vl vo atom bf && isPtr X.P.enums a vo && isPtr X.P.enums b vo &&
      (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == some (.int .long) && decide (0 < sz) && Slice.ptrDiffScaleOk sz
  | .logAnd a b, fl, vl, vo, atom, bf | .logOr a b, fl, vl, vo, atom, bf => expr X a fl vl vo atom bf && expr X b fl vl vo atom bf && isScalar X.P.enums a vo && isScalar X.P.enums b vo && qIsInt X.P.enums ty vo
  -- A `void` conditional has `void` operands (C17 6.5.15p3: a `void`
  -- operand pairs only with another; p5: the result is `void` then, and
  -- only then), so that it has no value.
  | .cond c a b, fl, vl, vo, atom, bf => expr X c fl vl vo atom bf && isScalar X.P.enums c vo && expr X a fl vl vo atom bf && expr X b fl vl vo atom bf &&
      (isVoidTy ty && isVoidTy a.ty && isVoidTy b.ty ||
        ((match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty)).isSome && tyOf X.P.enums a vo == (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) && tyOf X.P.enums b vo == (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty))
  -- A comma has the type of its right operand (C17 6.5.17p2), so a `void`
  -- comma has a `void` right operand and no value.
  | .comma a b, fl, vl, vo, atom, bf => expr X a fl vl vo atom bf && expr X b fl vl vo atom bf &&
      (isVoidTy ty && isVoidTy b.ty || ((match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty)).isSome && tyOf X.P.enums b vo == (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty))
  -- Or of a function designator (`&f`, `&*fp`; C17 6.5.3.2p3, fn-ptr
  -- F3b-i), to a pointer to a function of its slice type, as its decay
  -- is. Neither arm checks the exact C type (the first takes any result
  -- `qIsPtr` recognises, a slice object pointer or `void *`; `Slice.Ty`
  -- forgets pointee qualifiers): the slice check and the frontend's
  -- typing (`WellTyped`) do. With `vla`, the object arm alone.
  -- Not of an object with a volatile part other than a volatile object
  -- (`Slice.volObjTy`, #1190 (a); c-2c).
  | .addrOf e, fl, false, vo, atom, bf => lvalue X e fl false vo atom bf &&
      (qIsPtr X.P.enums ty vo || fnDesignator e && qIsFnPtr X.P.enums ty vo && (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == (match vo with | false => Slice.CType.slice? X.P.enums (.pointer e.ty) | true => Slice.CType.sliceV? X.P.enums (.pointer e.ty))) &&
      (!C.hasVolatile e.ty || Slice.volObjTy e.ty)
  | .addrOf e, fl, true, vo, atom, bf => lvalue X e fl true vo atom bf && qIsPtr X.P.enums ty vo && (!C.hasVolatile e.ty || Slice.volObjTy e.ty)
  -- A structure assignment (`aggAssignOk`): `r` is the lvalue conversion
  -- of a designator, typed as one, not as a value.
  | .assign l r, fl, false, vo, atom, false => lvalue X l fl false vo atom false && (isScalar X.P.enums l vo && expr X r fl false vo atom false && tyOf X.P.enums r vo == tyOf X.P.enums l vo && (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == tyOf X.P.enums l vo ||
      aggAssignOk X l r ty fl false vo atom false)
  | .assign l r, fl, false, vo, atom, true => (lvalue X l fl false vo atom true || bfLvalue X l fl false vo atom) && (isScalar X.P.enums l vo && expr X r fl false vo atom true && tyOf X.P.enums r vo == tyOf X.P.enums l vo && (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == tyOf X.P.enums l vo ||
      aggAssignOk X l r ty fl false vo atom true)
  | .assign l r, fl, true, vo, atom, false => lvalue X l fl true vo atom false && ((vtyOf X.P.enums l).isSome && expr X r fl true vo atom false && vtyOf X.P.enums r == vtyOf X.P.enums l &&
      Slice.QualType.vmSlice? X.P.enums ty == vtyOf X.P.enums l || aggAssignOk X l r ty fl true vo atom false)
  | .assign l r, fl, true, vo, atom, true => (lvalue X l fl true vo atom true || bfLvalue X l fl true vo atom) && ((vtyOf X.P.enums l).isSome && expr X r fl true vo atom true && vtyOf X.P.enums r == vtyOf X.P.enums l &&
      Slice.QualType.vmSlice? X.P.enums ty == vtyOf X.P.enums l || aggAssignOk X l r ty fl true vo atom true)
  -- The read-modify-writes are of a non-volatile lvalue only, at every
  -- `vol` (`C.NodeInSlice`'s condition on these nodes): a volatile one
  -- (`C.VolRMW`) is a completeness limit of the first flip of `vol`.
  | .compoundAssign op k l r ct c₁ c₂ _, fl, vl, vo, atom, false => arithOk k ((match vo with | false => QualType.slice? X.P.enums ct | true => Slice.QualType.sliceV? X.P.enums ct)) && lvalue X l fl vl vo atom false && isIntTy X.P.enums l vo &&
      -- The computation type is an integer type, not an enumerated one
      -- (a requirement of the slice and of the C rules, `C.NodeInSlice`,
      -- `Red.incDec`; C17 6.3.1.8 gives the computation type).
      !(ct.ty matches .enum _) &&
      expr X r fl vl vo atom false && rightOkC X.P.enums op r ct vo && qIsIntTy X.P.enums ct vo && (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == tyOf X.P.enums l vo &&
      (compoundConv c₁ c₂ && !qIsBool X.P.enums l.ty vo) && !l.ty.quals.volatile
  | .compoundAssign op k l r ct c₁ c₂ _, fl, vl, vo, atom, true => arithOk k ((match vo with | false => QualType.slice? X.P.enums ct | true => Slice.QualType.sliceV? X.P.enums ct)) && (lvalue X l fl vl vo atom true || bfLvalue X l fl vl vo atom) && isIntTy X.P.enums l vo &&
      -- The computation type is an integer type, not an enumerated one
      -- (a requirement of the slice and of the C rules, `C.NodeInSlice`,
      -- `Red.incDec`; C17 6.3.1.8 gives the computation type).
      !(ct.ty matches .enum _) &&
      expr X r fl vl vo atom true && rightOkC X.P.enums op r ct vo && qIsIntTy X.P.enums ct vo && (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == tyOf X.P.enums l vo &&
      (compoundConv c₁ c₂ && !qIsBool X.P.enums l.ty vo) && !l.ty.quals.volatile
  | .ptrCompoundAssign l i sz _, fl, vl, vo, atom, bf => lvalue X l fl vl vo atom bf && isPtr X.P.enums l vo && expr X i fl vl vo atom bf && isIntTy X.P.enums i vo &&
      (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == tyOf X.P.enums l vo && decide (0 < sz) && !l.ty.quals.volatile
  | .incDec _ _ l k ct _, fl, vl, vo, atom, false => arithOk k ((match vo with | false => QualType.slice? X.P.enums ct | true => Slice.QualType.sliceV? X.P.enums ct)) && lvalue X l fl vl vo atom false && isIntTy X.P.enums l vo && qIsIntTy X.P.enums ct vo &&
      !(ct.ty matches .enum _) &&
      ((match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == tyOf X.P.enums l vo && !qIsBool X.P.enums l.ty vo) && !l.ty.quals.volatile
  | .incDec _ _ l k ct _, fl, vl, vo, atom, true => arithOk k ((match vo with | false => QualType.slice? X.P.enums ct | true => Slice.QualType.sliceV? X.P.enums ct)) && (lvalue X l fl vl vo atom true || bfLvalue X l fl vl vo atom) && isIntTy X.P.enums l vo && qIsIntTy X.P.enums ct vo &&
      !(ct.ty matches .enum _) &&
      ((match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == tyOf X.P.enums l vo && !qIsBool X.P.enums l.ty vo) && !l.ty.quals.volatile
  | .ptrIncDec _ _ l _, fl, vl, vo, atom, bf => lvalue X l fl vl vo atom bf && isPtr X.P.enums l vo && (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == tyOf X.P.enums l vo &&
      !l.ty.quals.volatile
  -- A call through a variadic type is typed at the type it passes its
  -- arguments as (`callType`: the trailing ones at their own types); so is
  -- a call without a prototype (all of them), whose callee's definition
  -- takes those types (`Slice.unprotoCallOk`).
  | .call fn args fty _, fl, false, vo, atom, bf => (callee X fn || (expr X fn fl false vo atom bf && isFnPtrE X.P.enums fn vo)) &&
      funTypeOk X.P.enums (callType fty args) fl vo && retMatches X.P.enums fty ty fl vo &&
      callArity fty args && argList X args.toList (callType fty args).params fl false vo atom bf &&
      (calleeCompat X fty fn && Slice.unprotoCallOk X.P.functions fn fty args)
  -- With `vla`, a call through a type with variably modified parameters
  -- (`int (*)[*]`), its arguments at their views (`argList`).
  | .call fn args fty _, fl, true, vo, atom, bf => callee X fn && funTypeOkV X.P.enums (callType fty args) fl && retMatches X.P.enums fty ty fl vo &&
      callArity fty args && argList X args.toList (callType fty args).params fl true vo atom bf &&
      (calleeCompat X fty fn && Slice.unprotoCallOk X.P.functions fn fty args)
  -- `va_start(ap, parmN)` and `va_end(ap)` (`C.Red.vaStart`,
  -- `C.Red.vaEnd`), of type `void`: the one operand `ap` decayed, a
  -- pointer of the slice (`Slice.checkVaUses` restricts its form).
  | .builtin .vaStart ⟨[e]⟩ _ _, fl, vl, vo, atom, bf | .builtin .vaEnd ⟨[e]⟩ _ _, fl, vl, vo, atom, bf =>
      expr X e fl vl vo atom bf && isPtr X.P.enums e vo && isVoidTy ty
  -- `va_copy(dest, src)` (`C.Red.vaCopy`), of type `void`: both operands
  -- decayed, pointers of the slice (`Slice.checkVaUses` restricts their form).
  | .builtin .vaCopy ⟨[d, e]⟩ _ _, fl, vl, vo, atom, bf =>
      expr X d fl vl vo atom bf && isPtr X.P.enums d vo && expr X e fl vl vo atom bf && isPtr X.P.enums e vo && isVoidTy ty
  -- `va_arg(ap, T)` (`C.Red.vaArgReg`, `C.Red.vaArgOvf`) of an integer
  -- or pointer type of the slice that `Slice.vaArgTyOk` admits, or an
  -- enumerated one whose compatible type it admits; its
  -- operand a pointer of the slice (`Slice.checkVaUses` restricts it).
  | .vaArg e, fl, vl, vo, atom, bf => expr X e fl vl vo atom bf && isPtr X.P.enums e vo &&
      ((match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty)).isSome && Slice.vaArgTyOk X.P.enums ty.ty
  -- A byte swap or bit count of one operand (`bitBuiltinOk`), and
  -- `__builtin_unreachable()` and `__builtin_trap()`, of type `void`.
  | .builtin b ⟨[e]⟩ _ _, fl, vl, vo, atom, bf => expr X e fl vl vo atom bf && bitBuiltinOk b (tyOf X.P.enums e vo) ((match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty))
  | .builtin b ⟨[]⟩ _ _, _, _, _, _, _ => (b == .unreachable || b == .trap) && isVoidTy ty
  -- An overflow-checking addition, subtraction or multiplication
  -- (`C.Red.overflow`): two integer operands and a
  -- pointer to a non-volatile integer type of the slice (`ovfTargetOk`),
  -- of type `_Bool`.
  | .builtin (.overflow _) ⟨[a, b, p]⟩ _ _, fl, vl, vo, atom, bf => expr X a fl vl vo atom bf && expr X b fl vl vo atom bf && expr X p fl vl vo atom bf && isIntTy X.P.enums a vo &&
      isIntTy X.P.enums b vo && isPtr X.P.enums p vo && ovfTargetOk X.P.enums [a, b, p] && qIsBool X.P.enums ty vo
  -- `__builtin_memcpy(d, s, n)` (`C.Red.memcpy`): two pointers of the
  -- slice converted to `void *` and `const void *` (`memcpyPtrOk`), and a
  -- constant size from 0 to 4096 (`Slice.memcpyLen?`), of type `void *`.
  | .builtin .memcpy ⟨[d, s, n]⟩ _ _, fl, vl, vo, atom, bf => expr X d fl vl vo atom bf && expr X s fl vl vo atom bf && expr X n fl vl vo atom bf && memcpyPtrOk X.P.enums d &&
      memcpyPtrOk X.P.enums s && (Slice.memcpyLen? X.P.enums n).isSome && qIsVoidPtr ty
  -- With `vla`, the VLA nodes (lean-c-frontend docs/AST.md, *Variably
  -- modified types*): a canonical size and a stride are `size_t` rvalues
  -- (`qIsSizeT`), which read the saved bounds; a type name's bound is of
  -- a promoted integer type (`qIsPromoted`: its positivity is checked on
  -- that value, before its conversion to the hidden object's `size_t`,
  -- `C.Step.vlaBoundV`, C17 6.7.6.2p5), stored in a `size_t` object of
  -- the function at `size_t`'s layout (`boundObjOk`, as `Stmt.vlaBound`:
  -- `C.Red.vlaBoundL` stores it by the same `Initialise`), and the node has the value of the expression that
  -- uses the type (`rest`): `void`, the same slice or floating value, or
  -- a structure or union of the same type; the pointer arithmetic is on a pointer to a
  -- variable length array (`isVPtr`), as `ptrAdd`, `ptrDiff`,
  -- `ptrCompoundAssign` and `ptrIncDec` are on other pointers.
  | .vlaSizeof _ sz, fl, true, vo, atom, bf => expr X sz fl true vo atom bf && qIsSizeT X.P.enums X.T sz.ty && qIsSizeT X.P.enums X.T ty
  | .vlaBoundExpr b sz rest, fl, true, vo, atom, bf => (X.vars.find? (·.name == b)).any (boundObjOk X) && expr X sz fl true vo atom bf &&
      qIsPromoted X.P.enums sz.ty && expr X rest fl true vo atom bf &&
      (isVoidTy ty && isVoidTy rest.ty ||
        (Slice.QualType.vmSlice? X.P.enums ty).isSome && Slice.QualType.vmSlice? X.P.enums ty == Slice.QualType.vmSlice? X.P.enums rest.ty ||
        (QualType.flt? ty).isSome && QualType.flt? ty == QualType.flt? rest.ty ||
        (Slice.QualType.compObject? ty).isSome && ty.ty == rest.ty.ty)
  | .vmPtrAdd p i sz _, fl, true, vo, atom, bf => expr X p fl true vo atom bf && expr X i fl true vo atom bf && expr X sz fl true vo atom bf && isVPtr X.P.enums p &&
      isIntTy X.P.enums i vo && qIsSizeT X.P.enums X.T sz.ty && Slice.QualType.vmSlice? X.P.enums ty == vtyOf X.P.enums p
  | .vmPtrDiff a b sz, fl, true, vo, atom, bf => expr X a fl true vo atom bf && expr X b fl true vo atom bf && expr X sz fl true vo atom bf && isVPtr X.P.enums a &&
      isVPtr X.P.enums b && qIsSizeT X.P.enums X.T sz.ty && (ty.ty matches .int _) && (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == some (.int .long)
  | .vmPtrCompoundAssign l i sz _, fl, true, vo, atom, bf => lvalue X l fl true vo atom bf && isVPtr X.P.enums l && expr X i fl true vo atom bf && isIntTy X.P.enums i vo &&
      expr X sz fl true vo atom bf && qIsSizeT X.P.enums X.T sz.ty && Slice.QualType.vmSlice? X.P.enums ty == vtyOf X.P.enums l
  | .vmPtrIncDec _ _ l sz, fl, true, vo, atom, bf => lvalue X l fl true vo atom bf && isVPtr X.P.enums l && expr X sz fl true vo atom bf &&
      qIsSizeT X.P.enums X.T sz.ty && Slice.QualType.vmSlice? X.P.enums ty == vtyOf X.P.enums l
  -- Milestone 9 (docs/design/ATOMICS.md, A5-2): at `atom := true`, the
  -- value forms of the atomic operations on a scalar object (`atomTyOf`;
  -- not GCC's buffer forms), with the orders each allows (C17 7.17.7.1p2,
  -- 7.17.7.2p2), of the object's non-atomic type (a store's: `void`, or
  -- the stored value, `C.storeResult`); the integer read-modify-writes of
  -- `atomArithOp` on an object other than `_Bool`, with a right operand of
  -- the computation type (`rightOkC`), integer conversions (`atomConv`)
  -- and a computation type no narrower (`atomWidthOk`); the fences, of
  -- type `void`.
  | .atomicLoad obj o false, fl, vl, vo, true, bf => lvalue X obj fl vl vo true bf && (atomTyOf X obj).isSome &&
      o.isLoadOrder && (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == atomTyOf X obj
  | .atomicStore obj val o false, fl, vl, vo, true, bf => lvalue X obj fl vl vo true bf && (atomTyOf X obj).isSome &&
      o.isStoreOrder && expr X val fl vl vo true bf && tyOf X.P.enums val vo == atomTyOf X obj &&
      (isVoidTy ty || (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == atomTyOf X obj)
  | .atomicExchange obj val _ false, fl, vl, vo, true, bf => lvalue X obj fl vl vo true bf && (atomTyOf X obj).isSome &&
      expr X val fl vl vo true bf && tyOf X.P.enums val vo == atomTyOf X obj &&
      (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == atomTyOf X obj
  | .atomicRMW (.arith op k ct c₁ c₂ false) obj val _ _, fl, vl, vo, true, bf => atomArithOp op &&
      lvalue X obj fl vl vo true bf && (atomTyOf X obj).isSome && qIsIntTy X.P.enums (atomBase obj.ty) && !qIsBool X.P.enums (atomBase obj.ty) &&
      arithOk k (QualType.slice? X.P.enums ct) && qIsIntTy X.P.enums ct && !qIsBool X.P.enums ct && !(ct.ty matches .enum _) &&
      expr X val fl vl vo true bf && rightOkC X.P.enums op val ct vo &&
      atomConv c₁ c₂ && atomWidthOk X obj.ty ct &&
      (match vo with | false => QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty) == atomTyOf X obj
  | .atomicFence _, _, _, _, true, _ | .atomicSignalFence _, _, _, _, true, _ => isVoidTy ty
  | _, _, _, _, _, _ => false

/-- A function designator (C17 6.5.1p2, 6.5.3.2p4): a name, or a
dereference. Which name, and the dereferenced pointer's type, `lvalue`
and `node'` check. -/
def fnDesignator : Expr → Bool
  | .mk (.var (.global _ none)) _ _ _ | .mk (.deref _ _) _ _ _ => true
  | _ => false

/-- A structure assignment `l = r` (`C.Red.loadAgg` of `r`, then
`C.Red.assignAgg`), as the slice has it (`Slice.aggAssignShape`,
`Slice.copyOk`): `l`, the assignment and `r` are of one structure type
of the unit's table that the slice assigns, `r` is the lvalue
conversion of a designator `e` of that type, and neither designator is
volatile. Its value has no slice type: the slice admits it only where
the value is discarded, and `Typed` asks a value of a slice type
everywhere else. -/
def aggAssignOk (X : Ctx) (l r : Expr) (ty : QualType) (fl : Bool) (vla : Bool := false) (vol : Bool := false) (atom : Bool := false) (bf : Bool := false) : Bool :=
  match r with
  | .mk (.conv .lvalue e _ _ _) rty _ _ =>
    match l.ty.ty with
    | .composite c => lvalue X e fl vla vol atom bf && Slice.aggAssignShape ty l e rty && Slice.copyOk X.P.composites X.P.enums c
    | _ => false
  | _ => false

/-- A designator the lowering takes the address of. -/
def lvalue (X : Ctx) : Expr → (floats : Bool := false) → (vla : Bool := false) → (vol : Bool := false) → (atom : Bool := false) → (bf : Bool := false) → Bool
  | .mk (.var (.local x)) _ _ _, _, _, _, _, _ => (X.varTy x).isSome
  | .mk (.var (.global s none)) _ _ _, _, _, _, _, _ => (C.declLinkage X.P s).isSome
  -- A string literal of the unit (`C.Red.stringLit`), whose symbol no
  -- declaration of the unit takes (`C.Linked.resolve`).
  | .mk (.stringLit s) _ _ _, _, _, _, _, _ => (C.declLinkage X.P s).isNone && X.P.strings.any (·.symbol == s)
  -- A pointer to a function designates the function (C17 6.5.3.2p4),
  -- which decays again (`fnDesignator`) or is the operand of `&` in
  -- `&*fp`, which suppresses the decay (6.3.2.1p4, 6.5.3.2p3).
  | .mk (.deref e _) _ _ _, fl, false, vo, atom, bf => expr X e fl false vo atom bf && (isPtr X.P.enums e vo || isFnPtrE X.P.enums e vo)
  -- With `vla`, also through a pointer to a variable length array (`*p`
  -- for `int (*p)[n]`: a row of the array, `isVPtr`).
  | .mk (.deref e _) _ _ _, fl, true, vo, atom, bf => expr X e fl true vo atom bf && isVPtr X.P.enums e
  | .mk (.member e c i) _ _ _, fl, vl, vo, atom, bf => lvalue X e fl vl vo atom bf && decide (e.cat = .lvalue) && memberOk X c i
  | _, _, _, _, _, _ => false

/-- A bit-field designator `x.f` (`.bitField x c i`, at `bf := true`;
bit-fields PR BF-3): `x` a designator of the structure or union `c`
(`lvalue`, an lvalue, not a structure value such as a call's: a
member of such a value is no designator, C17 6.5.2.3p3), neither `x` nor the field
`volatile` (`C.BFRedex` asks a non-volatile field; a volatile one has no
rule, docs/C-SEMANTICS.md, *Bit-fields*, *Outside the semantics*), and
the member a bit-field of the slice (`bfMemberOk`). A bit-field has no
address (C17 6.5.3.2p1), so `lvalue` stays false of it: only the lvalue
conversion, assignment, compound assignment and `++`/`--` take one. -/
def bfLvalue (X : Ctx) : Expr → (floats : Bool := false) → (vla : Bool := false) → (vol : Bool := false) → (atom : Bool := false) → Bool
  | .mk (.bitField x c i) ty _ _, fl, vl, vo, atom => lvalue X x fl vl vo atom true && decide (x.cat = .lvalue) &&
      x.ty.ty == .composite c && !x.ty.quals.volatile && !ty.quals.volatile && bfMemberOk X c i ty
  | _, _, _, _, _ => false

/-- The callee of a call: a named function the unit declares. -/
def callee (X : Ctx) : Expr → Bool
  | .mk (.conv .functionDecay (.mk (.var (.global f none)) _ _ _) _ _ _) _ _ _ => (C.declLinkage X.P f).isSome
  | _ => false

/-- The arguments of a call, each of its parameter's type (with
`floats`, also of its floating type). An argument of an enumerated type
is an enumerated parameter's (the frontend converts an argument to its
parameter's type), of the slice where the parameter is
(docs/design/ENUMS.md E3-ii). -/
def argList (X : Ctx) : List Expr → List QualType → (floats : Bool := false) → (vla : Bool := false) → (vol : Bool := false) → (atom : Bool := false) → (bf : Bool := false) → Bool
  | [], [], _, _, _, _, _ => true
  | e :: es, q :: qs, false, false, vo, atom, bf => expr X e false false vo atom bf && tyOf X.P.enums e vo == (match vo with | false => QualType.slice? X.P.enums q | true => Slice.QualType.sliceV? X.P.enums q) && ((match vo with | false => QualType.slice? X.P.enums q | true => Slice.QualType.sliceV? X.P.enums q)).isSome && argList X es qs false false vo atom bf
  | e :: es, q :: qs, true, false, vo, atom, bf => expr X e true false vo atom bf && sameVal X.P.enums e.ty q vo &&
      (((match vo with | false => QualType.slice? X.P.enums q | true => Slice.QualType.sliceV? X.P.enums q)).isSome || (QualType.flt? q).isSome) && argList X es qs true false vo atom bf
  -- With `vla`, at the variably modified views (`sameValV`): the two views
  -- of a parameter (`[*]` and `[n]`) agree, the bound erased (C17
  -- 6.7.6.2p6, 6.7.6.3p15).
  | e :: es, q :: qs, fl, true, vo, atom, bf => expr X e fl true vo atom bf && sameValV X.P.enums e.ty q &&
      ((Slice.QualType.vmSlice? X.P.enums q).isSome || fl && (QualType.flt? q).isSome) && argList X es qs fl true vo atom bf
  | _, _, _, _, _, _, _ => false
end

/-- The subobject at offset `off`, of type `sty`, lies within the object
of type `ty`: both have sizes, and it ends before the object does (the
frontend's layout puts every member and element within its object). -/
def fits (X : Ctx) (ty : QualType) (off : Nat) (sty : QualType) : Bool :=
  match C.objSize X.T X.P.composites X.P.enums sty.ty, C.objSize X.T X.P.composites X.P.enums ty.ty with
  | some n, some N => decide (off + n ≤ N)
  | _, _ => false

/-- At `atom := true`, whether an explicit initialiser stores into a
volatile `_Atomic` subobject `sty` at `path` of `ty`: by its own qualifier
or an enclosing object's (`C.volAbove`, C17 6.5.2.3p3). The lowering has
no volatile atomic (`Lower.initStep` refuses it, docs/design/CONCURRENCY.md
1.4). -/
def atomVolInit (X : Ctx) (ty : QualType) (path : Array SubobjectStep) (sty : QualType) : Bool :=
  sty.ty.isAtomic && (sty.quals.volatile || C.volAbove X.P.composites ty path.toList)

/-- An initialisation step of the object of type `ty`: the subobject
exists (`C.subobject`) within the object (`fits`), and a store stores a
value of its type, at the subobject's own type (`!C.inheritsVol`: not
volatile only through an enclosing object, which `C.Step.initStore`
stores at the inherited type); a zero initialisation's subobject satisfies
`!C.hasVolatile` and is not inside a volatile object (`!C.volAbove`).
That check is stricter than the semantic one, `C.Step.initZero`, which
asks `C.inheritsVol` false or a structure or union, and so also zeroes
an unqualified complex or `nullptr_t` leaf or a structure inside a
volatile object by a plain write. The checker refuses all of them. For
the intake's refusals see `Slice.checkObjTy`
for a volatile-qualified object and `Slice.checkCompObj` for an
aggregate with a volatile member); a string step's array is
`fits` and admitted by `Slice.strArrOk` (see there; for the semantic
rule see `C.Step.initString`). At `atom := true`, a store into a volatile
`_Atomic` subobject is refused (`atomVolInit`): it is viewed at its
atomic type, which has no slice type. -/
def initStep (X : Ctx) (ty : QualType) : InitStep → (floats : Bool := false) → (vla : Bool := false) → (vol : Bool := false) → (atom : Bool := false) → (bf : Bool := false) → Bool
  | .store path e, false, false, vo, atom, bf => match C.subobject X.T X.P.composites X.P.enums ty path.toList with
    | some (off, sty) => ((match vo with | false => QualType.slice? X.P.enums (atomView (atom && !atomVolInit X ty path sty) sty) | true => Slice.QualType.sliceV? X.P.enums (atomView (atom && !atomVolInit X ty path sty) sty))).isSome && expr X e false false vo atom bf && tyOf X.P.enums e vo == (match vo with | false => QualType.slice? X.P.enums (atomView (atom && !atomVolInit X ty path sty) sty) | true => Slice.QualType.sliceV? X.P.enums (atomView (atom && !atomVolInit X ty path sty) sty)) &&
        fits X ty off sty && !C.inheritsVol X.P.composites ty path.toList sty
    | none => false
  -- With `floats`, also a store of a floating value into a floating subobject.
  | .store path e, true, false, vo, atom, bf => match C.subobject X.T X.P.composites X.P.enums ty path.toList with
    | some (off, sty) => (((match vo with | false => QualType.slice? X.P.enums (atomView (atom && !atomVolInit X ty path sty) sty) | true => Slice.QualType.sliceV? X.P.enums (atomView (atom && !atomVolInit X ty path sty) sty))).isSome || (QualType.flt? (atomView (atom && !atomVolInit X ty path sty) sty)).isSome) && expr X e true false vo atom bf &&
        sameVal X.P.enums e.ty (atomView (atom && !atomVolInit X ty path sty) sty) vo && fits X ty off sty &&
        !C.inheritsVol X.P.composites ty path.toList sty
    | none => false
  -- With `vla`, also a store of a pointer to a variable length array
  -- (`int (*p)[n] = a;`), at the variably modified views.
  | .store path e, fl, true, vo, atom, bf => match C.subobject X.T X.P.composites X.P.enums ty path.toList with
    | some (off, sty) => ((Slice.QualType.vmSlice? X.P.enums sty).isSome || fl && (QualType.flt? sty).isSome) &&
        expr X e fl true vo atom bf && sameValV X.P.enums e.ty sty && fits X ty off sty &&
        !C.inheritsVol X.P.composites ty path.toList sty
    | none => false
  | .zero path, _, _, _, _, _ => match C.subobject X.T X.P.composites X.P.enums ty path.toList with
    | some (off, sty) => fits X ty off sty && !C.hasVolatile sty &&
        !C.volAbove X.P.composites ty path.toList
    | none => false
  -- An array initialised from a string literal (`C.Step.initString`).
  | .string path units count, _, _, _, _, _ => match C.subobject X.T X.P.composites X.P.enums ty path.toList with
    | some (off, sty) => fits X ty off sty && Slice.strArrOk X.P.composites ty path sty units count
    | none => false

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
  | .switch _ _ | .expr _ | .init _ _ | .goto _ | .computedGoto _ | .break | .continue | .ret _ | .null
  | .vlaBound .. | .vlaAlloc .. | .vlaFree _ | .vmDecl _ | .vmStatic .. | .asm .. | .pragma _ => []

def caseRangesArr : Array Stmt → List (Int × Int)
  | ⟨ss⟩ => caseRangesList ss

def caseRangesList : List Stmt → List (Int × Int)
  | [] => []
  | s :: ss => caseRanges s ++ caseRangesList ss
end

/-- `x` is a variable length array object of the function (`vla`). -/
def isVlaObj (X : Ctx) (x : String) : Bool := (X.varTy x).any fun q => (Slice.QualType.vlaObject? X.P.enums q).isSome

/-- The view of an object of a variably modified type that is not a
variable length array, the object a `vmDecl` or `vmStatic` marker
declares (C17 6.7.6.2p2): a value of `Slice.QualType.vmSlice?`, or a
fixed, positive array of them (`int (*p[2])[n]`), with the number of
elements. Its size is fixed at translation. -/
def vmObjView? (es : Array EnumInfo) : QualType → Option (Ty × Nat)
  | .mk (.array e (.fixed n)) q _ =>
    if Slice.sliceQuals q && n > 0 then (Slice.QualType.vmSlice? es e).map (·, n) else none
  | t => (Slice.QualType.vmSlice? es t).map (·, 1)

/-- `q` is the type of a marker's object (`vmObjView?`), variably
modified: a run-time length at some depth. Not a variable length array
(`isVlaObj`), whose allocation declares it. -/
def isVmObj (es : Array EnumInfo) (q : QualType) : Bool := (vmObjView? es q).any (·.1.hasVla)

/-- The backing global's type `b` of a `vmStatic` marker's type `m`: the
same type, constructor by constructor, array lengths, qualifiers and
alignments included, except that where `m` has a variable dimension `b`
has `[*]` or an incomplete one, the type the frontend erases the bound
from (C17 6.7.6.2p2, p4, p6), never the bound itself, which is a block's.
Typedef spellings are not compared. -/
def vmBacks : QualType → QualType → Bool
  | .mk (.array e (.variable _)) q _, .mk (.array e' .unspecified) q' _
  | .mk (.array e (.variable _)) q _, .mk (.array e' .incomplete) q' _ => q == q' && vmBacks e e'
  | .mk (.array _ (.variable _)) _ _, _ => false
  | .mk (.array e n) q _, .mk (.array e' n') q' _ => n == n' && q == q' && vmBacks e e'
  | .mk (.pointer t) q _, .mk (.pointer t') q' _ => q == q' && vmBacks t t'
  | .mk t q _, .mk t' q' _ => t == t' && q == q'

/-- A jump statement (C17 6.8.6): what a `vlaExit` wraps. -/
def isJump : Stmt → Bool
  | .goto _ | .break | .continue | .ret _ => true
  | _ => false

/-- The variable length array a statement allocates, possibly labelled:
its scope begins there (`stmtScoped`, with `vla`). -/
def vlaAllocs : Stmt → List String
  | .vlaAlloc a _ _ => [a]
  | .case _ _ s | .default s | .label _ s => vlaAllocs s
  | _ => []

/-- An expression with no store, call, builtin or read of a volatile
object at any node (`Slice.ExprNode.noEffect`). -/
def noEffect (e : Expr) : Bool := !Slice.Expr.anyNode (fun n => !Slice.ExprNode.noEffect n) e

/-- A call `fn(args)` of type `ty` whose result is returned in memory
(`C.retInMem`, psABI §3.2.3; Quake Q5 PR C2-low-1b): the callee and the
call's type as the `.call` arm of `node'` has them, at a type
`callType fty args` that is prototyped and not variadic, through a
type that is not variadic, with parameters `funTypeOk` admits at the
flag and a result returned in memory, of the call's type; the callee
and the arguments have no effect (`noEffect`). -/
def memCallOk (X : Ctx) (fn : Expr) (args : Array Expr) (fty : FunType) (ty : QualType) (fl vo atom bf : Bool) : Bool :=
  (callee X fn || (expr X fn fl false vo atom bf && isFnPtrE X.P.enums fn vo)) && noEffect fn &&
    args.toList.all noEffect && !fty.variadic && !(callType fty args).variadic && (callType fty args).prototyped &&
    (match fl with
      | false => (callType fty args).params.all (sigTyOk X.P.enums · vo)
      | true => (callType fty args).params.all (fun q => sigTyOk X.P.enums q vo || (QualType.flt? q).isSome)) &&
    C.retInMem X.T X.P.composites X.P.enums fty.ret.ty && ty.ty == fty.ret.ty &&
    callArity fty args && argList X args.toList (callType fty args).params fl false vo atom bf &&
    (calleeCompat X fty fn && Slice.unprotoCallOk X.P.functions fn fty args)

/-- The two expression statements with a call whose result is returned
in memory that the typing admits (Quake Q5 PR C2-low-1b): the call, its
value discarded, and a structure assignment from it to a
designator `l` of no effect, not volatile, of the call's type, which the
slice copies (`Slice.copyOk`). Nowhere else is such a call typed
(`funTypeOk`). -/
def memStmt (X : Ctx) (e : Expr) (fl vo atom bf : Bool) : Bool :=
  match e with
  | .mk (.call fn args fty _) ty _ _ => memCallOk X fn args fty ty fl vo atom bf
  | .mk (.assign l (.mk (.call fn args fty _) rty _ _)) ty _ _ =>
    match l.ty.ty with
    | .composite c => lvalue X l fl false vo atom bf && noEffect l && !l.ty.quals.volatile && memCallOk X fn args fty rty fl vo atom bf &&
        rty.ty == l.ty.ty && ty.ty == l.ty.ty && Slice.copyOk X.P.composites X.P.enums c
    | _ => false
  | _ => false

/-- `return x;` of a structure result returned in memory (`C.retInMem`,
psABI §3.2.3; Quake Q5 PR C1b-ii-b), on the elaborated operand: the
lvalue conversion (C17 6.3.2.1p2) of the name of a local `x` of the
function (an automatic object, 6.2.4p5, 6.9.1p9), declared not
volatile, of the result's structure type. It is the only return of a
structure the typing admits (#1359); a source operand the frontend
elaborates to this node (a `_Generic` selecting `x`, 6.5.1.1p3) is
admitted with it. The conversion's value has the unqualified type of
`x` (6.3.2.1p2); a return converts its value to the function's return
type as if by assignment when the types differ (6.8.6.4p3), here the
same structure type. The types compared are the structure types
(`QualType.ty`), without qualifiers or typedef spellings. -/
def retMem (X : Ctx) (ret : QualType) : Expr → Bool
  | .mk (.conv .lvalue (.mk (.var (.local x)) xt _ _) _ _ _) t _ _ =>
    C.retInMem X.T X.P.composites X.P.enums ret.ty &&
      (X.varTy x).any (fun vt => !vt.quals.volatile && vt.ty == ret.ty) && !xt.quals.volatile &&
      xt.ty == ret.ty && t.ty == ret.ty
  | _ => false

mutual
/-- The typing facts of a statement of a function with result type `ret`.
A statement expression at statement position (`Stmt.voidStmtExpr?`) has
those of its statements, which are of the forms it may have
(`seStmtsOk`). -/
def stmt (X : Ctx) (ret : QualType) : Stmt → (floats : Bool := false) → (vla : Bool := false) → (vol : Bool := false) → (atom : Bool := false) → (bf : Bool := false) → (mem : Bool := false) → Bool
  | .expr e, fl, vl, vo, atom, bf, mem =>
    match _h : Stmt.voidStmtExpr? (.expr e) with
    | some body => seStmtsOk body && stmts X ret body fl vl vo atom bf mem
    -- Or a call returned in memory at statement position (`memStmt`).
    | none => expr X e fl vl vo atom bf || !vl && mem && memStmt X e fl vo atom bf
  | .init x steps, fl, vl, vo, atom, bf, _ => match X.varTy x with
    | some ty => (C.initPre ty steps).all (initStep X ty · fl vl vo atom bf)
    | none => false
  | .block xs body, fl, vl, vo, atom, bf, mem => xs.toList.all (fun x => (X.varTy x).isSome) && stmts X ret body fl vl vo atom bf mem
  | .ite c t e, false, vl, vo, atom, bf, mem => expr X c false vl vo atom bf && isScalar X.P.enums c vo && stmt X ret t false vl vo atom bf mem && stmt X ret e false vl vo atom bf mem
  | .while c b, false, vl, vo, atom, bf, mem => expr X c false vl vo atom bf && isScalar X.P.enums c vo && stmt X ret b false vl vo atom bf mem
  | .doWhile b c, false, vl, vo, atom, bf, mem => expr X c false vl vo atom bf && isScalar X.P.enums c vo && stmt X ret b false vl vo atom bf mem
  | .for c st b _, false, vl, vo, atom, bf, mem =>
    (match c with
      | some c => expr X c false vl vo atom bf && isScalar X.P.enums c vo
      | none => true) &&
    (match st with
      | some e => expr X e false vl vo atom bf
      | none => true) && stmt X ret b false vl vo atom bf mem
  -- With `floats`, a controlling expression may be floating (C17
  -- 6.8.4.1p1, 6.8.5p2: a scalar type), and a function return a
  -- floating value.
  | .ite c t e, true, vl, vo, atom, bf, mem => expr X c true vl vo atom bf && (isScalar X.P.enums c vo || isFlt c) && stmt X ret t true vl vo atom bf mem && stmt X ret e true vl vo atom bf mem
  | .while c b, true, vl, vo, atom, bf, mem => expr X c true vl vo atom bf && (isScalar X.P.enums c vo || isFlt c) && stmt X ret b true vl vo atom bf mem
  | .doWhile b c, true, vl, vo, atom, bf, mem => expr X c true vl vo atom bf && (isScalar X.P.enums c vo || isFlt c) && stmt X ret b true vl vo atom bf mem
  | .for c st b _, true, vl, vo, atom, bf, mem =>
    (match c with
      | some c => expr X c true vl vo atom bf && (isScalar X.P.enums c vo || isFlt c)
      | none => true) &&
    (match st with
      | some e => expr X e true vl vo atom bf
      | none => true) && stmt X ret b true vl vo atom bf mem
  | .break, _, _, _, _, _, _ | .continue, _, _, _, _, _, _ => true
  | .ret (some e), false, vl, vo, atom, bf, _ => (expr X e false vl vo atom bf && ((match vo with | false => QualType.slice? X.P.enums ret | true => Slice.QualType.sliceV? X.P.enums ret)).isSome && tyOf X.P.enums e vo == (match vo with | false => QualType.slice? X.P.enums ret | true => Slice.QualType.sliceV? X.P.enums ret)) ||
      retMem X ret e
  | .ret (some e), true, vl, vo, atom, bf, _ => (expr X e true vl vo atom bf && (((match vo with | false => QualType.slice? X.P.enums ret | true => Slice.QualType.sliceV? X.P.enums ret)).isSome || (QualType.flt? ret).isSome) &&
      sameVal X.P.enums e.ty ret vo) || retMem X ret e
  | .ret none, _, _, _, _, _, _ => isVoidTy ret
  | .null, _, _, _, _, _, _ => true
  | .switch e b, fl, vl, vo, atom, bf, mem => expr X e fl vl vo atom bf && isIntTy X.P.enums e vo && stmt X ret b fl vl vo atom bf mem &&
      (caseRanges b).all fun r => constOk X.P.enums e.ty r.1 vo && constOk X.P.enums e.ty r.2 vo
  | .case _ _ s, fl, vl, vo, atom, bf, mem | .default s, fl, vl, vo, atom, bf, mem | .label _ s, fl, vl, vo, atom, bf, mem => stmt X ret s fl vl vo atom bf mem
  | .goto _, _, _, _, _, _, _ => true
  -- With `vla`, the VLA statements (lean-c-frontend docs/AST.md,
  -- *Variably modified types*): a declarator's bound, of a promoted
  -- integer type, stored in a `size_t` object of the function (as for
  -- `vlaBoundExpr`); an allocation of a variable length array object
  -- (`Slice.QualType.vlaObject?`) of a `size_t` canonical size, at the
  -- object's own alignment (`LocalVar.align`); a block's cleanup and a
  -- jump's, of such objects, the latter around a `goto`, `break`,
  -- `continue` or `return` (`isJump`); and the markers of a variably
  -- modified declaration that is not of a variable length array
  -- (`isVmObj`): an object of the function, and a global of no linkage,
  -- lifted from the block and defined, whose type is the marker's with
  -- its variable dimensions erased (`vmBacks`). A bound's object has the
  -- layout of `size_t` (`boundObjOk`).
  | .vlaBound b sz, fl, true, vo, atom, bf, _ => (X.vars.find? (·.name == b)).any (boundObjOk X) && expr X sz fl true vo atom bf && qIsPromoted X.P.enums sz.ty
  | .vlaAlloc a sz al, fl, true, vo, atom, bf, _ => (X.vars.find? (·.name == a)).any (fun v =>
      (Slice.QualType.vlaObject? X.P.enums v.type).isSome && v.align == al) && expr X sz fl true vo atom bf && qIsSizeT X.P.enums X.T sz.ty
  | .vlaFree xs, _, true, _, _, _, _ => xs.toList.all (isVlaObj X)
  | .vlaExit xs j, fl, true, vo, atom, bf, mem => xs.toList.all (isVlaObj X) && isJump j && stmt X ret j fl true vo atom bf mem
  | .vmDecl x, _, true, _, _, _, _ => (X.varTy x).any (isVmObj X.P.enums)
  | .vmStatic g ty, _, true, _, _, bf, _ => isVmObj X.P.enums ty && (X.P.globals.toList.find? (·.symbol == g)).any fun v =>
      v.linkage == .none && v.status != .declaration && vmBacks ty v.type
  | .vlaBound .., _, _, _, _, _, _ | .vlaAlloc .., _, _, _, _, _, _ | .vlaFree _, _, _, _, _, _, _ | .vlaExit .., _, _, _, _, _, _ | .vmDecl _, _, _, _, _, _, _
  | .vmStatic .., _, _, _, _, _, _ | .asm .., _, _, _, _, _, _ | .pragma _, _, _, _, _, _, _ | .computedGoto _, _, _, _, _, _, _ => false
  termination_by s => sizeOf s
  decreasing_by all_goals first | exact VerifiedCC.Frontend.Stmt.voidStmtExpr?_sizeOf _h | decreasing_tactic

def stmts (X : Ctx) (ret : QualType) : Array Stmt → (floats : Bool := false) → (vla : Bool := false) → (vol : Bool := false) → (atom : Bool := false) → (bf : Bool := false) → (mem : Bool := false) → Bool
  | ⟨ss⟩, fl, vl, vo, atom, bf, mem => stmtList X ret ss fl vl vo atom bf mem
  termination_by ss => sizeOf ss

def stmtList (X : Ctx) (ret : QualType) : List Stmt → (floats : Bool := false) → (vla : Bool := false) → (vol : Bool := false) → (atom : Bool := false) → (bf : Bool := false) → (mem : Bool := false) → Bool
  | [], _, _, _, _, _, _ => true
  | s :: ss, fl, vl, vo, atom, bf, mem => stmt X ret s fl vl vo atom bf mem && stmtList X ret ss fl vl vo atom bf mem
  termination_by ss => sizeOf ss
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
  | .var (.global _ _) | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ | .labelAddr .. => []
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => exprLocals e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vmPtrIncDec _ _ a b =>
      exprLocals a ++ exprLocals b
  -- A type name's bound names its bound object too.
  | .vlaBoundExpr x a b => x :: (exprLocals a ++ exprLocals b)
  | .cond c t e | .vmPtrAdd c t e _ | .vmPtrDiff c t e | .atomicCompareExchange c t e _ _ _ _ _
  | .vmPtrCompoundAssign c t e _ =>
      exprLocals c ++ exprLocals t ++ exprLocals e
  | .call f args _ _ => exprLocals f ++ exprArrLocals args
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
def stmtScoped (inScope : List String) : Stmt → (vla : Bool := false) → Bool
  | .expr e, vl =>
    match _h : Stmt.voidStmtExpr? (.expr e) with
    | some body => stmtArrScoped inScope body vl
    | none => exprScoped inScope e
  | .init x steps, _ => x ∈ inScope && steps.toList.all fun
      | .store _ e => exprScoped inScope e
      | _ => true
  | .block xs body, vl => stmtArrScoped (inScope ++ xs.toList) body vl
  | .ite c t e, vl => exprScoped inScope c && stmtScoped inScope t vl && stmtScoped inScope e vl
  | .while c b, vl | .doWhile b c, vl => exprScoped inScope c && stmtScoped inScope b vl
  | .for c st b _, vl =>
    (match c with
      | some c => exprScoped inScope c
      | none => true) &&
    (match st with
      | some e => exprScoped inScope e
      | none => true) && stmtScoped inScope b vl
  | .ret (some e), _ => exprScoped inScope e
  | .ret none, _ | .null, _ | .break, _ | .continue, _ => true
  | .switch e b, vl => exprScoped inScope e && stmtScoped inScope b vl
  | .case _ _ s, vl | .default s, vl | .label _ s, vl => stmtScoped inScope s vl
  | .goto _, _ => true
  -- With `vla`: a bound object, an array freed, a variably modified
  -- object marked, is in scope; an array enters its scope at its
  -- allocation (`stmtListScoped`, `vlaAllocs`), and a `vlaExit`'s jump is
  -- in the scope of the arrays it frees.
  | .vlaBound b e, true => b ∈ inScope && exprScoped inScope e
  | .vlaAlloc _ e _, true => exprScoped inScope e
  | .vlaFree xs, true => xs.toList.all (· ∈ inScope)
  | .vlaExit xs j, true => xs.toList.all (· ∈ inScope) && stmtScoped inScope j true
  | .vmDecl x, true => x ∈ inScope
  | .vmStatic .., true => true
  | .vlaBound .., _ | .vlaAlloc .., _ | .vlaFree _, _ | .vlaExit .., _ | .vmDecl _, _ | .vmStatic .., _ | .asm .., _
  | .pragma _, _ | .computedGoto _, _ => false
  termination_by s => sizeOf s
  decreasing_by all_goals first | exact VerifiedCC.Frontend.Stmt.voidStmtExpr?_sizeOf _h | decreasing_tactic

def stmtArrScoped (inScope : List String) : Array Stmt → (vla : Bool := false) → Bool
  | ⟨ss⟩, vl => stmtListScoped inScope ss vl
  termination_by ss => sizeOf ss

def stmtListScoped (inScope : List String) : List Stmt → (vla : Bool := false) → Bool
  | [], _ => true
  | s :: ss, false => stmtScoped inScope s && stmtListScoped inScope ss
  | s :: ss, true => stmtScoped inScope s true && stmtListScoped (inScope ++ vlaAllocs s) ss true
  termination_by ss => sizeOf ss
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
  | .expr _ | .init _ _ | .goto _ | .computedGoto _ | .break | .continue | .ret _ | .null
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
  | .expr _ | .init _ _ | .computedGoto _ | .break | .continue | .ret _ | .null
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

/-- An lvalue conversion carrying the entry-only marker (`fromCast`), which
only the semantics' read of a volatile parameter at entry has
(`C.paramRead`, `C.EntryRead`): the frontend marks only a kind a cast
performs (`CastFlagOK`, `ConvKind.castable`), never `lvalue`. -/
def entryMark : ExprNode → Bool
  | .conv .lvalue _ true _ _ => true
  | _ => false

/-- The typing facts of a function definition: no parameter is a
`_Bool`, and its parameters and locals have distinct names and object
types with a positive size (`objSize`, structures and unions of the
unit's table included) and a positive alignment dividing 16 (the
frame's, which the lowering's slots keep). C converts an argument to its
parameter's type at entry (`C.entryVal`), which for `_Bool` is a
comparison with 0 that the lowered entry, which stores the argument as
it is, would need the argument's value to be 0 or 1 for, a fact about
C's values of type `_Bool` that the proof does not track
(docs/C-SEMANTICS.md, *Known restrictions*). A variadic definition has a
prototype (an identifier list has no ellipsis, C17 6.7.6p1), which a
frontend type need not say, so it is asked here (`Slice.checkFunction`
refuses the rest). No expression of the body carries the entry-only
marker (`entryMark`): the read `C.volEntry` makes of a volatile
parameter is the semantics' own, never the program's (`C.EntryRead`). -/
def func (T : Target) (P : Program) (f : FunctionDecl) (b : FunctionBody) :
    (floats : Bool := false) → (vla : Bool := false) → (vol : Bool := false) → (atom : Bool := false) → (bf : Bool := false) → (mem : Bool := false) → Bool
  | false, false, vo, atom, bf, mem =>
    let vars := b.params.toList.map (·.var) ++ b.locals.toList
    let X : Ctx := { T, P, vars }
    b.params.toList.all (fun p => !qIsBool P.enums p.var.type vo) &&
    (vars.map (·.name)).Nodup &&
    vars.all (fun v => (C.objSize T P.composites P.enums v.type.ty).isSome && 0 < v.align &&
      (decide (16 % v.align = 0) && (C.objSize T P.composites P.enums v.type.ty).all (0 < ·))) &&
    b.params.toList.all (fun p => sigTyOk P.enums p.var.type vo) &&
    b.params.toList.map (fun p => (match vo with | false => QualType.slice? P.enums p.var.type | true => Slice.QualType.sliceV? P.enums p.var.type)) == (Slice.defType f b).params.map (fun q => (match vo with | false => QualType.slice? P.enums q | true => Slice.QualType.sliceV? P.enums q)) &&
    ((funTypeOk P.enums (Slice.namedType (Slice.defType f b)) false vo || defRetMemOk T P f b false vo) &&
      (f.type.prototyped || !f.type.variadic)) &&
    (b.params.toList.map (·.var.name) ++ blockVars b.body).Nodup &&
    stmt X f.type.ret b.body false false vo atom bf mem &&
    stmtScoped (b.params.toList.map (·.var.name)) b.body &&
    jumps false false b.body && (labelsOk b.body && !Slice.Stmt.anyNode entryMark b.body)
  -- With `floats`, also floating parameters, of the same floating types
  -- as the function type's.
  | true, false, vo, atom, bf, mem =>
    let vars := b.params.toList.map (·.var) ++ b.locals.toList
    let X : Ctx := { T, P, vars }
    b.params.toList.all (fun p => !qIsBool P.enums p.var.type vo) &&
    (vars.map (·.name)).Nodup &&
    vars.all (fun v => (C.objSize T P.composites P.enums v.type.ty).isSome && 0 < v.align &&
      (decide (16 % v.align = 0) && (C.objSize T P.composites P.enums v.type.ty).all (0 < ·))) &&
    b.params.toList.all (fun p => sigTyOk P.enums p.var.type vo || (QualType.flt? p.var.type).isSome) &&
    b.params.toList.map (fun p => (match vo with | false => QualType.slice? P.enums p.var.type | true => Slice.QualType.sliceV? P.enums p.var.type)) == (Slice.defType f b).params.map (fun q => (match vo with | false => QualType.slice? P.enums q | true => Slice.QualType.sliceV? P.enums q)) &&
    b.params.toList.map (fun p => QualType.flt? p.var.type) == (Slice.defType f b).params.map QualType.flt? &&
    ((funTypeOk P.enums (Slice.namedType (Slice.defType f b)) true vo || defRetMemOk T P f b true vo) &&
      (f.type.prototyped || !f.type.variadic)) &&
    (b.params.toList.map (·.var.name) ++ blockVars b.body).Nodup &&
    stmt X f.type.ret b.body true false vo atom bf mem &&
    stmtScoped (b.params.toList.map (·.var.name)) b.body &&
    jumps false false b.body && (labelsOk b.body && !Slice.Stmt.anyNode entryMark b.body)
  -- With `vla`, the variably modified views of the parameters
  -- (`Slice.QualType.vmSlice?`), and the variable length array objects
  -- (`Slice.QualType.vlaObject?`): such an object has no static size (C17
  -- 6.7.6.2p4; the allocation, `vlaAlloc`, gives it), only an alignment
  -- the frame keeps, and is declared by its allocation, in no block's
  -- list (lean-c-frontend docs/AST.md, *Variably modified types*).
  -- `vol` is not combined with `vla`: at `vla := true` the function is
  -- checked at `vol := false` (the variably modified views are strict).
  | fl, true, _, _, bf, _ =>
    let vars := b.params.toList.map (·.var) ++ b.locals.toList
    let X : Ctx := { T, P, vars }
    let bv := blockVars b.body
    b.params.toList.all (fun p => !qIsBool P.enums p.var.type) &&
    (vars.map (·.name)).Nodup &&
    vars.all (fun v => 0 < v.align && decide (16 % v.align = 0) &&
      if (Slice.QualType.vlaObject? P.enums v.type).isSome then !bv.contains v.name
      else (C.objSize T P.composites P.enums v.type.ty).any (0 < ·)) &&
    b.params.toList.all (fun p =>
      (Slice.QualType.vmSlice? P.enums p.var.type).isSome || fl && (QualType.flt? p.var.type).isSome) &&
    b.params.toList.map (fun p => Slice.QualType.vmSlice? P.enums p.var.type) ==
      (Slice.defType f b).params.map (Slice.QualType.vmSlice? P.enums) &&
    b.params.toList.map (fun p => QualType.flt? p.var.type) == (Slice.defType f b).params.map QualType.flt? &&
    (funTypeOkV P.enums (Slice.namedType (Slice.defType f b)) fl && (f.type.prototyped || !f.type.variadic)) &&
    (b.params.toList.map (·.var.name) ++ bv).Nodup &&
    stmt X f.type.ret b.body fl true false false bf &&
    stmtScoped (b.params.toList.map (·.var.name)) b.body true &&
    jumps false false b.body && (labelsOk b.body && !Slice.Stmt.anyNode entryMark b.body)

/-- A function type with a signature of the slice: its parameters and
result slice types (or `void`), so that the lowering gives it a signature
(`Lower.sigOf?`). (`funTypeOk` also asks a prototype.) -/
def sliceSig (es : Array EnumInfo) (f : FunType) : (floats : Bool := false) → (vol : Bool := false) → Bool
  | false, vo => f.params.all (sigTyOk es · vo) && (sigTyOk es f.ret vo || isVoidTy f.ret)
  | true, vo => f.params.all (fun q => sigTyOk es q vo || (QualType.flt? q).isSome) &&
      (sigTyOk es f.ret vo || (QualType.flt? f.ret).isSome || isVoidTy f.ret)

/-- Every function declaration the unit uses (`C.usedSyms`, as
`Lower.unit` keeps it in the lowered unit's `decls`) and does not define
has a signature of the slice (`sliceSig`), so that the lowering gives it
a signature (`Lower.sigOf?`) and keeps it: the startup memory's block of
a function the environment defines is then a declaration of the lowered
units (`Bridge.StartBlock.size`, `func`). `Slice` checks the
declarations its own references reach; this states it for the C
semantics' notion of use. -/
def usedDeclsOk (p : Program) (floats : Bool := false) (vol : Bool := false) : Bool :=
  p.functions.toList.all fun f => f.body.isSome || !(C.usedSyms p).contains f.symbol || sliceSig p.enums f.type floats vol

/-- **`Typed`**, with or without the floats slice (`floats`; `nodeF`):
the functions the unit defines have distinct symbols,
and so do all its functions (one entry per function, so that the C
semantics' `Linked.funDefIn` finds its definition),
the typing facts the lowering uses hold for each of them, every
declaration the unit uses is prototyped (it may be variadic), or has no
parameter list and is not variadic (`T f();`, which `Slice` admits only
called directly with no arguments, `Slice.unprotoDeclOk`,
`Slice.unprotoCallOk`; the lowering's `decls`,
`Lower.unit`, are those declarations;
`Target.Open.extNamesOf` lists only used ones), with a
signature of the slice (`usedDeclsOk`), every
global object the unit defines, or declares and uses (`C.usedSyms`, as
`Lower.unit` keeps them: the objects that get a startup block or reach
the lowering), has a type of positive size (C17 6.7.6.2p1: an array's
length is greater than zero, so `int a[0]` is a constraint violation).
(Every global's alignment being a positive power of two is the source
restriction `Bounds.alignPow2`: the frontend's `WellTyped` does not
state it, so it is not a typing fact; PR 21's fourth review.) An unused declaration takes no part in the program, so it
may have a type without a size here, `C.objSize` being `none` (a
`long double` object declared and not defined, whose type has no format
in the model and so no `C.objSize` on `x86_64_linux`, though
`C.layoutSize` gives it 16, or an array of unknown length).
With `vol` (volatile part (c), c-2a-iii-0), the slice types of the
typing facts are `Slice.QualType.sliceV?`'s, which admit `volatile`
(`sliceAt? vol`): a volatile lvalue of an integer or pointer type is
typed, read and stored, and a refusal of `_Bool` (`qIsBool`) refuses a
`volatile _Bool` too. A volatile lvalue is not read-modify-written (a
compound assignment, C17 6.5.16.2p3, or a prefix or postfix `++` or
`--`, 6.5.3.1p2-3, 6.5.2.4p2-3), at any `vol`: a completeness limit of
the first flip of `vol` (c-2c), which stays through iii-3 (the
lowering's simulation of `C.VolRMW`) and is lifted by a second flip
after it. The floating types, the
variably modified views, `memcpy`'s pointers, the overflow builtins'
targets, structure and union assignment, and the left operand of a
compound assignment computed in a floating type (`x += 1.0` on a
`volatile int`: `Red.fcompound` reads and writes a nonvolatile object,
and `C.VolRMWRedex` computes in an integer type) stay strict. `vol` is not
combined with `vla`: at `vla := true` the functions and the used
declarations are checked at `vol := false`. `check` pins `vol := false`.
With `atom` (milestone 9, docs/design/ATOMICS.md, A5-2), the value forms
of the atomic operations on a scalar object are typed (`node'`, `atomTyOf`)
and an `_Atomic` subobject is initialised at its non-atomic type
(`atomView`); `check` pins `atom := false` until A6. With `bf`
(bit-fields PR BF-3), a non-volatile bit-field of an integer type of
the slice (`bfMemberOk`) of a designated structure or union
(`bfLvalue`) may be the designator of a load, an assignment, a compound
assignment, a `++` or a `--`, subject to that node's other checks in
`node'`; `check` pins `bf := false` until BF-5.
With `mem` and not `vla` (C2-low-1b), a call returned in memory at statement
position (`memStmt`) is typed; `check` pins `mem := false` until the lowering
simulates it (C2-low-1b-iii). -/
def checkAt (floats : Bool) (p : Program) (vla : Bool := false) (vol : Bool := false) (atom : Bool := false) (bf : Bool := false) (mem : Bool := false) : Bool :=
  (p.functions.toList.filterMap fun f => if f.body.isSome then some f.symbol else none).Nodup &&
  (p.functions.toList.map (·.symbol)).Nodup &&
  (p.globals.toList.filter fun g => g.status != .declaration || (C.usedSyms p).contains g.symbol).all
    (fun g => (C.objSize Target.x86_64_linux p.composites p.enums g.type.ty).any (0 < ·)) &&
  p.functions.toList.all (fun f => match f.body with
    | some b => func Target.x86_64_linux p f b floats vla vol atom bf mem
    | none => !(C.usedSyms p).contains f.symbol || f.type.prototyped ||
        f.type.params.isEmpty && !f.type.variadic) &&
  usedDeclsOk p floats (vol && !vla)

/-- **The typing facts of the language the compiler accepts**: `checkAt`
with the floats slice. With `Slice.check`, the one place the floats
flag is pinned: the compiler compiles floating code since #692's S3b
(docs/design/FLOATS.md, section 16). `vla` is `false`; `vol` is `true`
(volatile part (c), c-2c's first flip): the intake admits volatile
objects of integer types and fixed arrays of them, read, assigned and
indexed (`Slice.volObjTy`, `Slice.ExprNode.volForbidden?`). The flip
lands once no `generalised by c-2a-iii-2` pin is left in VerifiedCC
other than the `generalised by c-2a-iii-2d` labels (iii-2d lifts the
volatile-parameter and local-initialiser completeness limits, which this
flip keeps); once c-2a-iii-2e (the lowering's totality at `vol := true`),
c-2a-iii-2f (`vol` threaded through `lowerAt` and `sourceCheckAt`) and
the strict function-pointer views of `Slice.QualType.sliceV?` and
`elemV?` (#1405) are in; and once a concrete program with a volatile
global that the flipped lowering accepts shows the volatile proofs are
not vacuous: `SettingVolTests`' unit
`volatile int v; int f(void) { v = 3; return v; }`, which the intake
refuses at `vol := false`, lowers at `vol := true` to a volatile store
and load of `v`, links, and has the whole simulation (`rUnit_refines`,
by `correctAt`); at any state of the simulation whose redex is its read
of `v`, the lowering's invariant puts the read in `v`'s block
(`rRead_block`). `atom` and `bf` are `false`. -/
def check (p : Program) : Bool := checkAt true p false true

end VerifiedCC.Frontend.Typed

namespace VerifiedCC.Frontend

/-- The typing facts with or without the floats slice (`Typed.checkAt`). -/
def TypedAt (floats : Bool) (p : LeanCFrontend.Ast.Program) : Prop := Typed.checkAt floats p false true = true

/-- **`Typed`**, decidable: the typing facts of the first slice's
lowering (`Typed.check`), with the floats slice (`TypedAt true`):
those of the language the compiler accepts. -/
def Typed (p : LeanCFrontend.Ast.Program) : Prop := Typed.check p = true

instance (p : LeanCFrontend.Ast.Program) : Decidable (Typed p) := inferInstanceAs (Decidable (_ = true))

end VerifiedCC.Frontend
