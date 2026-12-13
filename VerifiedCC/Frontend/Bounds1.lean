/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Frontend.Slice1

/-!
# `Bounds1`: the first slice's bound on parameter counts

`docs/design/COMPILER-ARCH.md`, *Lowering* (`Bounds1`): every function
type the unit defines or calls has at most six parameters.

Justification: the first slice passes every argument in the six integer
argument registers of the System V AMD64 ABI (`rdi`, `rsi`, `rdx`, `rcx`,
`r8`, `r9`; psABI §3.2.3), and the target lifting's external calls read
exactly those (`Boundary.arity`). Arguments on the stack come with the
varargs and ABI slice, which removes this predicate. Nothing else is
bounded: frame sizes and displacements have a general lowering, and
symbol distances are premises on the link (PLAN.md, *Totality*).

Like `Slice1.InSlice1`, `Bounds1` is a named, decidable source predicate
of the totality theorem, checkable independently of the compiler: `check`
lists every function type that breaks it, with its position.

Owner: lane A.
-/

namespace VerifiedCC.Frontend.Bounds1

open LeanCFrontend LeanCFrontend.Ast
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

/-- Every function type the unit defines (with its body's calls) that has
more than six parameters. -/
def check (p : Program) : Array Rejection :=
  p.functions.foldl (fun acc f =>
    match f.body with
    | some b => acc ++ tooMany f.loc s!"the function '{f.name}'" f.type ++ checkStmt b.body
    | none => acc) #[]

end VerifiedCC.Frontend.Bounds1

namespace VerifiedCC.Frontend

/-- **`Bounds1`**, the first slice's bound as a source predicate: no
function the unit defines, and no call in it, has more than six
parameters. -/
def Bounds1 (p : LeanCFrontend.Ast.Program) : Prop := (Bounds1.check p).isEmpty = true

instance (p : LeanCFrontend.Ast.Program) : Decidable (Bounds1 p) := inferInstanceAs (Decidable (_ = true))

end VerifiedCC.Frontend
