/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Program

/-!
# Which programs expose a block

A sample theorem's statement (docs/design/TRACKER-THEOREMS.md, section
3.5) reserves address space for the blocks a program exposes, and gives
it a top-level caller that allocates nothing at the entry, when the
program **may expose** a block: `Exposes S`, a syntactic test of the
units' function bodies. It holds when some body has
* a conversion of a pointer to an integer (`ConvKind.pointerToInt`, C17
  6.3.2.3p6: `(uintptr_t)arena_words`), which, for a pointer into a
  block, can reveal the block's address (`Mem.PtrToInt`); or
* a call with an argument of pointer type that is not a direct call of a
  function the units define (`printf`, a function with external linkage
  and no definition in the units; or a call through a pointer, which may
  reach one). A direct call is recognised syntactically: a callee that
  is a global function-typed `var` under `functionDecay` (`calleeSym`);
  any other callee expression (`(&putstr)(…)`, `(*fp)(…)`) counts as
  unknown, the cheap direction. At a call of the environment, passing a
  pointer into a block reveals and exposes that block (`Mem.PtrToInt`,
  through the argument's conversion to the ABI), and the closure then
  shares it and the blocks reachable from it (`Mem.ExposeClosure`),
  which can reveal those too. Which function a direct call names is resolved in the calling
  unit (`Defines`: C17 6.2.2), so another unit's `static` function of the
  same name does not hide it.

The test is not the semantics' notion of exposure, and need not be: it
only selects the statement's form, and errs toward `true`, the cheap
direction. `Exposes S = true` adds a premise on the startup (the
reservation, which the corollary's initial states meet,
`Top.imageStart_headroom`, under the corollary's compile and load
premises and `StartupClass`) and selects the caller `Libc.noEntryAlloc`,
which rejects an allocating entry (the environment's violation when the
entry is otherwise well formed, `EnvViolation`) and under which
`Realizable`'s witness must run: both narrow what the theorem
covers, so neither makes it false. A program that exposes in a way the
walk does not see (a structure argument holding a pointer, a pointer's
bytes read through a character type, a file-scope initialiser, a pointer
stored in an exported object and reachable at a call of `putchar(int)`)
gets the statement without them, which is stronger and can be harder to
prove: its `Safe` conjunct can fail for want of an address, and the row's
proof then fails, a completeness limit, never a false theorem. A program
selected that exposes nothing gets a theorem that covers fewer startups
and environments than it could: weaker, not false. The published rows
fib, hanoi, rgb and ptrdiff, which expose nothing, are not selected, and
units shaped like hello's, times', fizzbuzz's and arena's, which do, are
(`tests/lean/ExposesTests.lean`).
-/

namespace TrackerTheorems.Common

open VerifiedCC VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

mutual
/-- `P` holds of some node of the expression (statement expressions and
compound literals included). -/
def Expr.anyNode (P : ExprNode → Bool) : Expr → Bool
  | .mk n _ _ _ => ExprNode.anyNode P n
def ExprNode.anyNode (P : ExprNode → Bool) (n : ExprNode) : Bool :=
  P n || match n with
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. => false
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e | .atomicLoad e _ _ =>
    Expr.anyNode P e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ =>
    Expr.anyNode P a || Expr.anyNode P b
  | .cond a b c | .atomicCompareExchange a b c _ _ _ _ _ | .vmPtrAdd a b c _ | .vmPtrDiff a b c =>
    Expr.anyNode P a || Expr.anyNode P b || Expr.anyNode P c
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    Expr.anyNode P a || Expr.anyNode P b
  | .vmPtrCompoundAssign a b c _ =>
    Expr.anyNode P a || Expr.anyNode P b || Expr.anyNode P c
  | .atomicFence _ | .atomicSignalFence _ => false
  | .call f ⟨args⟩ _ _ => Expr.anyNode P f || Expr.anyNodeL P args
  | .builtin _ ⟨args⟩ _ _ => Expr.anyNodeL P args
  | .compoundLit _ ⟨steps⟩ => InitStep.anyNodeL P steps
  | .stmtExpr _ ⟨body⟩ v => Stmt.anyNodeL P body || Expr.anyNodeO P v
def Expr.anyNodeO (P : ExprNode → Bool) : Option Expr → Bool
  | none => false
  | some e => Expr.anyNode P e
def Expr.anyNodeL (P : ExprNode → Bool) : List Expr → Bool
  | [] => false
  | e :: es => Expr.anyNode P e || Expr.anyNodeL P es
def InitStep.anyNodeL (P : ExprNode → Bool) : List InitStep → Bool
  | [] => false
  | .store _ v :: ss => Expr.anyNode P v || InitStep.anyNodeL P ss
  | _ :: ss => InitStep.anyNodeL P ss
def Stmt.anyNode (P : ExprNode → Bool) : Stmt → Bool
  | .expr e => Expr.anyNode P e
  | .init _ ⟨steps⟩ => InitStep.anyNodeL P steps
  | .block _ ⟨body⟩ => Stmt.anyNodeL P body
  | .ite c a b => Expr.anyNode P c || Stmt.anyNode P a || Stmt.anyNode P b
  | .while c s | .switch c s => Expr.anyNode P c || Stmt.anyNode P s
  | .doWhile s c => Stmt.anyNode P s || Expr.anyNode P c
  | .for c st s _ => Expr.anyNodeO P c || Expr.anyNodeO P st || Stmt.anyNode P s
  | .case _ _ s | .default s | .label _ s => Stmt.anyNode P s
  | .ret e => Expr.anyNodeO P e
  | .computedGoto e => Expr.anyNode P e
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => false
  | .vlaBound _ e | .vlaAlloc _ e _ => Expr.anyNode P e
  | .vlaExit _ j => Stmt.anyNode P j
  | .asm _ ⟨outs⟩ ⟨ins⟩ => Expr.anyNodeL P outs || Expr.anyNodeL P ins
def Stmt.anyNodeL (P : ExprNode → Bool) : List Stmt → Bool
  | [] => false
  | s :: ss => Stmt.anyNode P s || Stmt.anyNodeL P ss
end

/-- The symbol a direct call's callee designates: a function designator
(`var` of a global of function type), through its function-to-pointer
decay (C17 6.3.2.1p4). A call through a pointer object (the lvalue
conversion of an object of pointer type, 6.3.2.1p2) has none. -/
def calleeSym : Expr → Option String
  | .mk (.conv .functionDecay e _ _ _) _ _ _ => calleeSym e
  | .mk (.var (.global s _)) (.mk (.function _) _ _) _ _ => some s
  | _ => none

/-- An expression of pointer type. -/
def Expr.isPtr (e : Expr) : Bool :=
  match e.ty with
  | .mk (.pointer _) _ _ => true
  | _ => false

/-- **The node may expose a block** (module documentation), where
`defined s` says that the function the symbol `s` designates in the
node's unit has a definition in the units: a pointer-to-integer
conversion, or a call with a pointer argument whose callee is not a
direct call of a defined function. -/
def exposesNode (defined : String → Bool) : ExprNode → Bool
  | .conv .pointerToInt _ _ _ _ => true
  | .call f args _ _ => !((calleeSym f).map defined).getD false && args.toList.any Expr.isPtr
  | _ => false

/-- **The function `s` names in unit `u` of `S` is defined in the
units**: by the linkage of `u`'s declaration of `s` (C17 6.2.2), its
symbol (`symOf`: the unit's own for internal linkage, the link's for
external) has a definition (`Linked.funDefs`). A unit's `static`
function of the same name as another unit's external call does not
count for that call. -/
def Defines (S : C.Linked) (u : Nat) (s : String) : Bool :=
  match S.units[u]? with
  | some P => match declLinkage P s with
    | some l => !(S.funDefs (symOf u s l)).isEmpty
    | none => false
  | none => false

/-- **The program `S` may expose a block** (module documentation): some
function body of a unit `u` has a node that `exposesNode (Defines S u)`
selects. -/
def Exposes (S : C.Linked) : Bool :=
  S.units.zipIdx.any fun (P, u) => P.functions.toList.any fun f =>
    match f.body with
    | some b => Stmt.anyNode (exposesNode (Defines S u)) b.body
    | none => false

end TrackerTheorems.Common
