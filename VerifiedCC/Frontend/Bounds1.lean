/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Frontend.Slice1
import VerifiedCC.C.Program

/-!
# `Bounds1`: the first slice's bounds on parameter counts and object sizes

`docs/design/COMPILER-ARCH.md`, *Lowering* (`Bounds1`): every function
type the unit defines, declares and uses (calls, or takes the address of
in an initialiser), or calls has at most six parameters, and every
object the unit defines, or declares and uses, is smaller than `2 ^ 62`
bytes, as is its flattened initialiser.

Justification: the first slice passes every argument in the six integer
argument registers of the System V AMD64 ABI (`rdi`, `rsi`, `rdx`, `rcx`,
`r8`, `r9`; psABI §3.2.3), and the target lifting's external calls read
exactly those (`Boundary.arity`). Arguments on the stack come with the
varargs and ABI slice, which removes this bound. The object size bound is
an implementation limit (C17 5.2.4.1 allows translation limits; no object
can exceed the address space, x86-64 user space being `2 ^ 47` bytes):
emission's sizes and padding are 63-bit assembler operands. Nothing else
is bounded: frame sizes and displacements have a general lowering, and
symbol distances are premises on the link (PLAN.md, *Totality*).

Like `Slice1.InSlice1`, `Bounds1` is a named, decidable source predicate
of the totality theorem, checkable independently of the compiler: `check`
lists every function type that breaks it, with its position.

Owner: lane A.
-/

namespace VerifiedCC.Frontend.Bounds1

open CFrontend CFrontend.Ast
open VerifiedCC.Frontend.Slice1 (Rejection)

/-- The largest number of parameters of the first slice. -/
def maxParams : Nat := 6

/-- A rejection of a function type with too many parameters. -/
def tooMany (loc : SrcPos) (what : String) (f : FunType) : Array Rejection :=
  if f.params.length ≤ maxParams then #[] else
    #[{ id := "bounds1.params", loc := some loc,
        message := s!"{what} has {f.params.length} parameters; the first slice passes at most {maxParams}, all in registers" }]

mutual
/-- The calls of an expression whose function type has too many
parameters. -/
def checkExpr : Expr → Array Rejection
  | .mk node _ _ loc => checkNode loc node

def checkNode (loc : SrcPos) : ExprNode → Array Rejection
  | .var _ | .intConst _ | .floatConst _ | .stringLit _ => #[]
  | .conv _ e | .unary _ _ e | .logNot e | .deref e | .addrOf e | .member e _ _ | .bitField e _ _
  | .incDec _ _ e _ _ | .ptrIncDec _ _ e _ | .vaArg e => checkExpr e
  | .arith _ _ a b | .cmp _ _ a b | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ | .ptrCompoundAssign a b _ _ =>
      checkExpr a ++ checkExpr b
  | .cond c a b => checkExpr c ++ checkExpr a ++ checkExpr b
  | .call fn args fty => tooMany loc "a call" fty ++ checkExpr fn ++ checkArgs args
  | .builtin _ args => checkArgs args
  | .compoundLit _ _ | .stmtExpr _ _ _ => #[]

def checkArgs : Array Expr → Array Rejection
  | ⟨es⟩ => checkExprList es

def checkExprList : List Expr → Array Rejection
  | [] => #[]
  | e :: es => checkExpr e ++ checkExprList es
end

def checkInitStep : InitStep → Array Rejection
  | .store _ v => checkExpr v
  | _ => #[]

mutual
/-- The calls of a statement whose function type has too many
parameters. -/
def checkStmt : Stmt → Array Rejection
  | .expr e => checkExpr e
  | .init _ steps => steps.foldl (fun acc st => acc ++ checkInitStep st) #[]
  | .block _ body => checkStmts body
  | .ite c t e => checkExpr c ++ checkStmt t ++ checkStmt e
  | .while c b | .doWhile b c | .switch c b => checkExpr c ++ checkStmt b
  | .for c s b => (c.map checkExpr).getD #[] ++ (s.map checkExpr).getD #[] ++ checkStmt b
  | .case _ _ s | .default s | .label _ s => checkStmt s
  | .ret (some e) => checkExpr e
  | .ret none | .null | .goto _ | .break | .continue => #[]

def checkStmts : Array Stmt → Array Rejection
  | ⟨ss⟩ => checkStmtList ss

def checkStmtList : List Stmt → Array Rejection
  | [] => #[]
  | s :: ss => checkStmt s ++ checkStmtList ss
end

/-- The largest object size of the first slice, exclusive. -/
def maxObjSize : Nat := 2 ^ 62

/-- The length in bytes of an item of a flattened initialiser. -/
def itemLen : DataItem → Nat
  | .zeros n => n
  | .int w _ => w
  | .float32 _ => 4
  | .float64 _ => 8
  | .addr _ _ => 8

/-- An object the unit defines, or declares and uses (as `Lower.unit`
keeps it), that is too large: its type's size, or its initialiser's
length, at least `maxObjSize`. -/
def checkGlobal (p : Program) (g : GlobalVar) : Array Rejection :=
  if g.status != .declaration || (VerifiedCC.C.usedSyms p).contains g.symbol then
    (if (VerifiedCC.C.sizeOf Target.x86_64_linux g.type.ty).all (· < maxObjSize) then #[] else
      #[{ id := "bounds1.size", loc := some g.loc,
          message := s!"the global '{g.name}' is of 2^62 bytes or more, beyond the first slice's objects" }]) ++
    (match g.init with
     | some i => if (i.flat.toList.map itemLen).sum < maxObjSize then #[] else
        #[{ id := "bounds1.size", loc := some g.loc,
            message := s!"the initialiser of the global '{g.name}' is of 2^62 bytes or more, beyond the first slice's objects" }]
     | none => #[])
  else #[]

/-- Every function type the unit defines (with its body's calls), or
declares and uses, that has more than six parameters, and every object it defines, or declares and
uses, that is too large. -/
def check (p : Program) : Array Rejection :=
  p.functions.foldl (fun acc f =>
    match f.body with
    | some b => acc ++ tooMany f.loc s!"the function '{f.name}'" f.type ++ checkStmt b.body
    | none =>
      -- A declaration the unit uses (as `Lower.unit` keeps it), whether
      -- called or not: an initialiser may take its address.
      if (VerifiedCC.C.usedSyms p).contains f.symbol then
        acc ++ tooMany f.loc s!"the function '{f.name}'" f.type
      else acc) #[] ++
  p.globals.toList.foldl (fun acc g => acc ++ checkGlobal p g) #[]

end VerifiedCC.Frontend.Bounds1

namespace VerifiedCC.Frontend

/-- **`Bounds1`**, the first slice's bounds as a source predicate: no
function the unit defines, or declares and uses, and no call in it, has
more than six parameters, and no object it defines, or declares and uses, nor the
initialiser of one, is of `2 ^ 62` bytes or more. -/
def Bounds1 (p : CFrontend.Ast.Program) : Prop := (Bounds1.check p).isEmpty = true

instance (p : CFrontend.Ast.Program) : Decidable (Bounds1 p) := inferInstanceAs (Decidable (_ = true))

end VerifiedCC.Frontend
