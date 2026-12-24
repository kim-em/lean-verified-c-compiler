/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Ast.Program

/-!
# The statements of a variable length array's storage

The progress invariant at the flag `va` (`Flags.va`, milestone 9,
docs/design/VLA.md section 10, the PR 2 row) covers the variably
modified forms that need no storage of their own: the bounds
(`vlaBound`, `vlaBoundExpr`), `sizeof` of a variably modified type,
pointer arithmetic through a pointer to a variable length array and the
markers `vmDecl` and `vmStatic`. The statements of a variable length
array object's storage, its allocation (`vlaAlloc`) and its release
(`vlaFree`, `vlaExit`), are left to VLA PR 3: `hasVlaStore` finds one at
any depth of a statement, in its expressions' statement expressions and
compound literals too, in the shape of `C.Stmt.hasDynAlloc`.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast

mutual
/-- A storage statement of a variable length array in a statement
expression of the expression, at any depth. -/
def Expr.hasVlaStore : Expr → Bool
  | .mk n _ _ _ => ExprNode.kidsVlaStore n

/-- A storage statement of a variable length array in the operands of
the node, its arguments, a compound literal's initialiser or a
statement expression. -/
def ExprNode.kidsVlaStore : ExprNode → Bool
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ | .labelAddr .. => false
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => Expr.hasVlaStore e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
      Expr.hasVlaStore a || Expr.hasVlaStore b
  | .cond a b c | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .atomicCompareExchange a b c _ _ _ _ _
  | .vmPtrCompoundAssign a b c _ =>
      Expr.hasVlaStore a || Expr.hasVlaStore b || Expr.hasVlaStore c
  | .call g args _ _ => Expr.hasVlaStore g || Expr.argsVlaStore args
  | .builtin _ args _ _ => Expr.argsVlaStore args
  | .compoundLit _ steps => Expr.stepsVlaStore steps
  | .stmtExpr _ body v => Stmt.arrVlaStore body || Expr.optVlaStore v

def Expr.argsVlaStore : Array Expr → Bool
  | ⟨es⟩ => Expr.listVlaStore es

def Expr.listVlaStore : List Expr → Bool
  | [] => false
  | e :: es => Expr.hasVlaStore e || Expr.listVlaStore es

def Expr.optVlaStore : Option Expr → Bool
  | none => false
  | some e => Expr.hasVlaStore e

def Expr.stepsVlaStore : Array InitStep → Bool
  | ⟨st⟩ => Expr.stepListVlaStore st

def Expr.stepListVlaStore : List InitStep → Bool
  | [] => false
  | .store _ e :: st => Expr.hasVlaStore e || Expr.stepListVlaStore st
  | _ :: st => Expr.stepListVlaStore st

/-- A storage statement of a variable length array in the statement, at
any depth: a `vlaAlloc`, `vlaFree` or `vlaExit`, or one in its
expressions or statements. -/
def Stmt.hasVlaStore : Stmt → Bool
  | .vlaAlloc _ _ _ | .vlaFree _ | .vlaExit _ _ => true
  | .expr e => Expr.hasVlaStore e
  | .init _ steps => Expr.stepsVlaStore steps
  | .block _ body => Stmt.arrVlaStore body
  | .ite c t e => Expr.hasVlaStore c || Stmt.hasVlaStore t || Stmt.hasVlaStore e
  | .while c b | .switch c b => Expr.hasVlaStore c || Stmt.hasVlaStore b
  | .doWhile b c => Stmt.hasVlaStore b || Expr.hasVlaStore c
  | .for c st b _ => Expr.optVlaStore c || Expr.optVlaStore st || Stmt.hasVlaStore b
  | .case _ _ b | .default b | .label _ b => Stmt.hasVlaStore b
  | .ret e => Expr.optVlaStore e
  | .vlaBound _ e | .computedGoto e => Expr.hasVlaStore e
  | .asm _ outs ins => Expr.argsVlaStore outs || Expr.argsVlaStore ins
  | .goto _ | .break | .continue | .null | .vmDecl _ | .vmStatic .. | .pragma _ => false

def Stmt.arrVlaStore : Array Stmt → Bool
  | ⟨ss⟩ => Stmt.listVlaStore ss

def Stmt.listVlaStore : List Stmt → Bool
  | [] => false
  | st :: ss => Stmt.hasVlaStore st || Stmt.listVlaStore ss
end

/-- A storage statement of a variable length array in an initialisation
step's expression. -/
def InitStep.hasVlaStore : InitStep → Bool
  | .store _ e => Expr.hasVlaStore e
  | _ => false

theorem Stmt.listVlaStore_mem : ∀ {ss : List Stmt}, Stmt.listVlaStore ss = false → ∀ s ∈ ss, Stmt.hasVlaStore s = false
  | [], _, _, hs => by cases hs
  | t :: ss, h, s, hs => by
    simp only [Stmt.listVlaStore, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.1 hs with rfl | hs
    · exact h.1
    · exact Stmt.listVlaStore_mem h.2 s hs

theorem Expr.stepListVlaStore_mem : ∀ {st : List InitStep}, Expr.stepListVlaStore st = false →
    ∀ s ∈ st, InitStep.hasVlaStore s = false
  | [], _, _, hs => by cases hs
  | t :: st, h, s, hs => by
    cases t <;> simp only [Expr.stepListVlaStore, Bool.or_eq_false_iff] at h <;>
      rcases List.mem_cons.1 hs with rfl | hs <;>
      first
        | exact h.1
        | exact Expr.stepListVlaStore_mem h.2 s hs
        | exact Expr.stepListVlaStore_mem h s hs
        | rfl

end VerifiedCC.Proof.Progress
