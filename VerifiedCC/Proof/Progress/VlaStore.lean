/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Ast.Program
import VerifiedCCSpec.C.EvalOrder

/-!
# The forms excluded from the progress invariant at `va`

The progress invariant at the flag `va` (`Flags.va`, milestone 9,
docs/design/VLA.md section 10, the PR 2 row, 2b-p) covers, of the
variably modified forms, the statement form of a bound (`vlaBound`,
with its value context `GoodCAt .vlaBound`) and the markers `vmDecl`
and `vmStatic` (and ordinary nodes over variably modified types, such as
a conversion of a pointer to a variable length array). Its guard
excludes the dedicated forms listed here at `va`, at any depth of a
statement, in its expressions' statement expressions and compound
literals too, in the shape of `C.Stmt.hasDynAlloc` (`hasVlaStore`):

* the statements of a variable length array object's storage, its
  allocation (`vlaAlloc`) and its release (`vlaFree`, `vlaExit`), VLA
  PR 3's;
* the expression nodes of `excludedNode`, those that write a hidden
  bound object or allocate dynamically: a type name's bound
  (`vlaBoundExpr`, `Red.vlaBoundL`) and `__builtin_alloca` in any of its
  forms; and pointer arithmetic on a pointer to a variable length array
  whose element size is not `exprEarlyOk true` (A5-3: a compound
  assignment's read may already be held when its element size starts,
  `Red.vmCompoundStrideHeld`, and no atomic operation may step while it
  is).
  The element sizes the frontend builds, reads of the saved bounds and
  arithmetic, are; VLA PR 2c discharges this on the compile path.

The nodes whose operands are `vmKids` (`vlaSizeof`, `vmPtrAdd`,
`vmPtrDiff`, `vmPtrCompoundAssign`, `vmPtrIncDec`), which write no bound
object and allocate nothing (the last two store into their pointer
object only), are not excluded otherwise: the expression invariant has a rule for
each (`GEAt.vm`; 2b-p-3).
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast

/-- The node itself is excluded at `va`: a type name's bound
(`vlaBoundExpr`, which stores into its bound object), a call of
`__builtin_alloca`, with or without its alignment and maximum (a wider
criterion than `C.allocaNode`'s), or pointer arithmetic on a pointer to
a variable length array whose element size (`C.vmStride`) is not
`C.exprEarlyOk true` (`VmSzOK`). -/
def excludedNode : ExprNode → Bool
  | .vlaBoundExpr .. | .builtin (.alloca ..) _ _ _ => true
  | .vmPtrAdd _ _ sz _ | .vmPtrDiff _ _ sz | .vmPtrCompoundAssign _ _ sz _ | .vmPtrIncDec _ _ _ sz =>
      !C.exprEarlyOk true sz
  | _ => false

mutual
/-- A node excluded at `va` (`excludedNode`) or a storage statement of a
variable length array in a statement expression, at any depth of the
expression. -/
def Expr.hasVlaStore : Expr → Bool
  | .mk n _ _ _ => excludedNode n || ExprNode.kidsVlaStore n

/-- A node excluded at `va` or a storage statement of a variable length
array in the operands of the node, its arguments, a compound literal's
initialiser or a statement expression. -/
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
statements, or a node excluded at `va` (`excludedNode`) in its
expressions. -/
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

/-- A form excluded at `va` in an initialisation step's expression: a
node of `excludedNode` or a storage statement of a variable length array
in a statement expression (`Expr.hasVlaStore`). -/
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
