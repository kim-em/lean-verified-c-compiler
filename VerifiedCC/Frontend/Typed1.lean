/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Frontend.Slice1
import VerifiedCC.C.Step

/-!
# `Typed1`: the typing facts the first slice's lowering uses

`docs/design/COMPILER-ARCH.md`, *Lowering*, *Totality*: until the
frontend's `WellTyped` judgement exists (lean-c-frontend milestones 5
and 6), the totality of the lowering is proved from this decidable
predicate on the AST, which states exactly the typing facts the lowering
relies on; later `WellTyped p → Typed1 p` is proved, and `Typed1`
disappears from the premises. It is about the AST only, never about the
lowering's result.

The facts, all at the first slice's types (`Slice1.Ty`: `int` and
pointers; `QualType.slice?`):

* every variable a function uses is one of its parameters or locals
  (`local`), or a symbol the unit declares (`global`);
* an integer constant is a value of `int`;
* every operator's operands and result have the types its node
  prescribes (`docs/AST.md` of the frontend): `int` for the `int`
  operators in `int` arithmetic, pointers for pointer arithmetic and
  comparison, the left operand's type for an assignment's right operand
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
* each parameter and each local has an object type of the slice, and
  their names are distinct; each local is an object of at most one
  block and no parameter is (so that the lowering's slots are each bound
  once);
* every global object has a type of positive size (C17 6.7.6.2p1:
  `int a[0]` is a constraint violation; the startup memory's blocks of
  the units' objects then have positive sizes).

Owner: lane A.
-/

namespace VerifiedCC.Frontend.Typed1

open CFrontend CFrontend.Ast
open VerifiedCC.Frontend.Slice1 (Ty QualType.slice? QualType.object? isVoidTy)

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
def isInt (e : Expr) : Bool := tyOf e == some .int

/-- `e` has a slice pointer type. -/
def isPtr (e : Expr) : Bool :=
  match tyOf e with
  | some (.ptr _) => true
  | _ => false

/-- `e` has a slice type (it has a value that is a scalar). -/
def isScalar (e : Expr) : Bool := (tyOf e).isSome

def qIsInt (q : QualType) : Bool := QualType.slice? q == some .int

def qIsPtr (q : QualType) : Bool :=
  match QualType.slice? q with
  | some (.ptr _) => true
  | _ => false

/-- The arithmetic of `int`. -/
def intArith : ArithKind → Bool
  | .signed 32 => true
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

/-- A function type of the slice: prototyped (`Slice1.checkFunType`), its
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
  | .mk (.conv .functionDecay (.mk (.var (.global f)) _ _ _)) _ _ _ =>
    match X.P.functions.toList.find? (·.symbol == f) with
    | some d => C.funCompat d.type fty
    | none => false
  | _ => false

mutual
/-- The typing facts of an expression (the node at its type). -/
def expr (X : Ctx) : Expr → Bool
  | .mk node ty _ _ => node' X ty node

def node' (X : Ctx) (ty : QualType) : ExprNode → Bool
  | .intConst v => qIsInt ty && decide (-2147483648 ≤ v ∧ v < 2147483648)
  | .conv .lvalue e => lvalue X e && isScalar e && QualType.slice? ty == tyOf e
  | .conv .arrayDecay e => lvalue X e && qIsPtr ty
  | .conv .toVoid e => expr X e && isVoidTy ty
  -- A null pointer constant is an integer constant expression or such an
  -- expression cast to `void *` (C17 6.3.2.3p3), never a `void`
  -- expression, whose nonexistent value shall not be used (6.3.2.2p1).
  | .conv .nullToPointer e => expr X e && isScalar e && qIsPtr ty
  | .conv .pointerToPointer e => expr X e && isPtr e && qIsPtr ty
  | .conv k e => intConv k && expr X e && isInt e && qIsInt ty
  | .unary _ k e => intArith k && expr X e && isInt e && qIsInt ty
  | .logNot e => expr X e && isScalar e && qIsInt ty
  | .arith _ k a b => intArith k && expr X a && expr X b && isInt a && isInt b && qIsInt ty
  | .cmp _ .pointer a b => expr X a && expr X b && isPtr a && isPtr b && qIsInt ty
  | .cmp _ k a b => (match k with | .signed 32 => true | _ => false) && expr X a && expr X b &&
      isInt a && isInt b && qIsInt ty
  | .ptrAdd p i _ _ => expr X p && expr X i && isPtr p && isInt i && qIsPtr ty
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
  | .compoundAssign _ k l r ct c₁ c₂ => intArith k && lvalue X l && isInt l && expr X r && isInt r &&
      qIsInt ct && qIsInt ty && compoundConv c₁ c₂
  | .ptrCompoundAssign l i _ _ => lvalue X l && isPtr l && expr X i && isInt i && QualType.slice? ty == tyOf l
  | .incDec _ _ l k ct => intArith k && lvalue X l && isInt l && qIsInt ct && qIsInt ty
  | .ptrIncDec _ _ l _ => lvalue X l && isPtr l && QualType.slice? ty == tyOf l
  | .call fn args fty => callee X fn && funTypeOk fty && retMatches fty ty && args.size == fty.params.length &&
      argList X args.toList fty.params && calleeCompat X fty fn
  | _ => false

/-- A designator the lowering takes the address of. -/
def lvalue (X : Ctx) : Expr → Bool
  | .mk (.var (.local x)) _ _ _ => (X.varTy x).isSome
  | .mk (.var (.global s)) _ _ _ => (C.declLinkage X.P s).isSome
  | .mk (.deref e) _ _ _ => expr X e && isPtr e
  | _ => false

/-- The callee of a call: a named function the unit declares. -/
def callee (X : Ctx) : Expr → Bool
  | .mk (.conv .functionDecay (.mk (.var (.global f)) _ _ _)) _ _ _ => (C.declLinkage X.P f).isSome
  | _ => false

/-- The arguments of a call, each of its parameter's type. -/
def argList (X : Ctx) : List Expr → List QualType → Bool
  | [], [] => true
  | e :: es, q :: qs => expr X e && tyOf e == QualType.slice? q && (QualType.slice? q).isSome && argList X es qs
  | _, _ => false
end

/-- An initialisation step of the object of type `ty`: the subobject
exists (`C.subobject`), and a store stores a value of its type; a zero
initialisation zeroes a scalar or an array of scalars. -/
def initStep (X : Ctx) (ty : QualType) : InitStep → Bool
  | .store path e => match C.subobject X.T ty path.toList with
    | some (_, sty) => (QualType.slice? sty).isSome && expr X e && tyOf e == QualType.slice? sty
    | none => false
  | .zero path => match C.subobject X.T ty path.toList with
    | some (_, sty) => (QualType.object? sty).isSome
    | none => false
  | .string _ _ _ => false

mutual
/-- The typing facts of a statement of a function with result type `ret`. -/
def stmt (X : Ctx) (ret : QualType) : Stmt → Bool
  | .expr e => expr X e
  | .init x steps => match X.varTy x with
    | some ty => steps.toList.all (initStep X ty)
    | none => false
  | .block xs body => xs.toList.all (fun x => (X.varTy x).isSome) && stmts X ret body
  | .ite c t e => expr X c && isScalar c && stmt X ret t && stmt X ret e
  | .while c b => expr X c && isScalar c && stmt X ret b
  | .ret (some e) => expr X e && (QualType.slice? ret).isSome && tyOf e == QualType.slice? ret
  | .ret none => isVoidTy ret
  | .null => true
  | _ => false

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
  | .while _ b | .doWhile b _ | .for _ _ b | .switch _ b | .case _ _ b | .default b | .label _ b => blockVars b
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
  | .var (.global _) | .intConst _ | .floatConst _ | .stringLit _ => []
  | .conv _ e | .unary _ _ e | .logNot e | .deref e | .addrOf e | .member e _ _ | .bitField e _ _
  | .incDec _ _ e _ _ | .ptrIncDec _ _ e _ | .vaArg e => exprLocals e
  | .arith _ _ a b | .cmp _ _ a b | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ | .ptrCompoundAssign a b _ _ =>
      exprLocals a ++ exprLocals b
  | .cond c t e => exprLocals c ++ exprLocals t ++ exprLocals e
  | .call f args _ => exprLocals f ++ exprArrLocals args
  | .builtin _ args => exprArrLocals args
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
  | .while c b => exprScoped inScope c && stmtScoped inScope b
  | .ret (some e) => exprScoped inScope e
  | .ret none | .null => true
  | _ => false

def stmtArrScoped (inScope : List String) : Array Stmt → Bool
  | ⟨ss⟩ => stmtListScoped inScope ss

def stmtListScoped (inScope : List String) : List Stmt → Bool
  | [] => true
  | s :: ss => stmtScoped inScope s && stmtListScoped inScope ss
end

/-- The typing facts of a function definition. -/
def func (T : Target) (P : Program) (f : FunctionDecl) (b : FunctionBody) : Bool :=
  let vars := b.params.toList.map (·.var) ++ b.locals.toList
  let X : Ctx := { T, P, vars }
  (vars.map (·.name)).Nodup &&
  vars.all (fun v => (C.sizeOf T v.type.ty).isSome && 0 < v.align) &&
  b.params.toList.all (fun p => (QualType.slice? p.var.type).isSome) &&
  b.params.toList.map (fun p => QualType.slice? p.var.type) == f.type.params.map QualType.slice? &&
  funTypeOk f.type &&
  (b.params.toList.map (·.var.name) ++ blockVars b.body).Nodup &&
  stmt X f.type.ret b.body &&
  stmtScoped (b.params.toList.map (·.var.name)) b.body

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
units (`Bridge.StartBlock.size`, `func`). `Slice1` checks the
declarations its own references reach; this states it for the C
semantics' notion of use. -/
def usedDeclsOk (p : Program) : Bool :=
  p.functions.toList.all fun f => f.body.isSome || !(C.usedSyms p).contains f.symbol || sliceSig f.type

/-- Every global object of the unit, declarations included, used or not,
has a positive power-of-two alignment (C17 6.2.8p4: every valid
alignment is a nonnegative integral power of two; an object's is
positive), so that the startup block of an object the units only
declare has an alignment that every declaration's divides
(`C.InitBlock.objEnv`): the largest. No valid program is rejected. -/
def alignPow2 (p : Program) : Bool :=
  p.globals.toList.all fun g => decide (0 < g.align) && 2 ^ Nat.log2 g.align == g.align

/-- **`Typed1`**: the functions the unit defines have distinct symbols,
and so do all its functions (one entry per function, so that the C
semantics' `Linked.funDefIn` finds its definition),
the typing facts the lowering uses hold for each of them, every
declaration the unit uses is prototyped (as `Slice1` checks; the
lowering's `decls`, `Lower.unit`, are those declarations), with a
signature of the slice (`usedDeclsOk`), every
global object the unit defines, or declares and uses (`C.usedSyms`, as
`Lower.unit` keeps them: the objects that get a startup block or reach
the lowering), has a type of positive size (C17 6.7.6.2p1: an array's
length is greater than zero, so `int a[0]` is a constraint violation),
and every global object has a positive power-of-two alignment
(`alignPow2`). An unused declaration takes no part in the program, so it
may have a type without a size here (a `double`, or an array of unknown
length). -/
def check (p : Program) : Bool :=
  (p.functions.toList.filterMap fun f => if f.body.isSome then some f.symbol else none).Nodup &&
  (p.functions.toList.map (·.symbol)).Nodup &&
  (p.globals.toList.filter fun g => g.status != .declaration || (C.usedSyms p).contains g.symbol).all
    (fun g => (C.sizeOf Target.x86_64_linux g.type.ty).any (0 < ·)) &&
  p.functions.toList.all (fun f => match f.body with
    | some b => func Target.x86_64_linux p f b
    | none => !(C.usedSyms p).contains f.symbol || f.type.prototyped) &&
  usedDeclsOk p &&
  alignPow2 p

end VerifiedCC.Frontend.Typed1

namespace VerifiedCC.Frontend

/-- **`Typed1`**, decidable: the typing facts of the first slice's
lowering (`Typed1.check`). -/
def Typed1 (p : CFrontend.Ast.Program) : Prop := Typed1.check p = true

instance (p : CFrontend.Ast.Program) : Decidable (Typed1 p) := inferInstanceAs (Decidable (_ = true))

/-! The conjuncts of `Typed1.check`, by name (so that a new conjunct
does not move every proof's projections). -/

section
open CFrontend CFrontend.Ast
variable {p : Program}

theorem Typed1.defsNodup (h : Typed1 p) :
    (p.functions.toList.filterMap fun f => if f.body.isSome then some f.symbol else none).Nodup := by
  simp only [Typed1, Typed1.check, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1
theorem Typed1.funcsNodup (h : Typed1 p) : (p.functions.toList.map (·.symbol)).Nodup := by
  simp only [Typed1, Typed1.check, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.2
theorem Typed1.globalSize (h : Typed1 p) :
    ∀ g ∈ p.globals.toList, (g.status != .declaration || (C.usedSyms p).contains g.symbol) = true →
      (C.sizeOf Target.x86_64_linux g.type.ty).any (0 < ·) = true := by
  simp only [Typed1, Typed1.check, Bool.and_eq_true, List.all_eq_true, List.mem_filter] at h
  exact fun g hg hk => h.1.1.1.2 g ⟨hg, hk⟩
theorem Typed1.funcs (h : Typed1 p) : ∀ f ∈ p.functions.toList, (match f.body with
    | some b => Typed1.func Target.x86_64_linux p f b
    | none => !(C.usedSyms p).contains f.symbol || f.type.prototyped) = true := by
  simp only [Typed1, Typed1.check, Bool.and_eq_true, List.all_eq_true] at h; exact h.1.1.2
theorem Typed1.usedDecls (h : Typed1 p) : Typed1.usedDeclsOk p = true := by
  simp only [Typed1, Typed1.check, Bool.and_eq_true] at h; exact h.1.2
theorem Typed1.aligns (h : Typed1 p) : Typed1.alignPow2 p = true := by
  simp only [Typed1, Typed1.check, Bool.and_eq_true] at h; exact h.2
end

end VerifiedCC.Frontend
