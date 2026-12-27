/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Expr
import VerifiedCCSpec.C.AddrTaken
import VerifiedCCSpec.C.AbiDomain
import VerifiedCCSpec.C.Asm
import VerifiedCCSpec.C.VolRMW
import VerifiedCCSpec.C.Atomic
import VerifiedCCSpec.C.InitOrder
import VerifiedCCSpec.Sem.Behaviour
import LeanCFrontend.Check.WellTyped

/-!
# Statements, calls, and the open semantics

The step relation of linked translation units interacting with an
environment (PLAN.md, *Open semantics*; docs/C-SEMANTICS.md), as a
labelled transition system in the sense of `VerifiedCC.Sem`:

* statements run with an explicit continuation (`Cont`), which records
  the remaining statements of each block, the blocks whose lifetimes end
  on leaving it, and the enclosing loops;
* a full expression is evaluated by `Red` steps at any evaluable
  position (`Plug`), and its value is then used as its context
  (`ExprCont`) says;
* a call to a function defined by one of the units suspends the caller's
  expression (with a `hole` for the result) and runs the callee; a call to
  a function of the environment is an `extCall` event, after which the
  environment has control (`State.wait`) until it returns (`extRet`),
  calls back (`callIn`), or terminates the process;
* an `asm` statement is foreign code too: an `asm` event, after which the
  environment has control during the block until it ends (`asmRet`),
  calls back (`callIn`, from a block with `asmMemory`: `asmRespOK`),
  terminates the process, or traps (docs/C-SEMANTICS.md, *Inline
  assembly*);
* while it has control, the environment may call functions shared
  with it (`CallInTarget`, within the ABI relation's domain,
  `DefCovered`), and read, write, allocate and free memory as `EnvOps`
  allows (in a block's own responses, as its permissions allow,
  `Mem.AsmOps`; with a block at the head, a callback, `exit` or `abort`
  carries input and output only, `asmRespOK`); external contracts (`EnvSpec`) restrict its responses
  to each external call and each `asm` block, and the top-level
  caller's contract (`EnvSpec.topLevel`) its responses with nothing
  pending. A response that breaks a contract leads to `envWrong`
  (`Sem.Beh.envBad`), not to undefined behaviour; which responses are
  violations and which have no step is `EnvViolation`'s and
  `AsmViolation`'s. A trap a block's contract rules out is no step at
  all (`Step.asmTrap`, `AsmContract.trap`).
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.Sem

/-- What to do with the value of a full expression (C11 6.8p4: the end
of a full expression is a sequence point; its footprint is dropped). -/
inductive ExprCont where
  /-- An expression statement: discard the value (C11 6.8.3p2). -/
  | discard
  /-- The controlling expression of `if (c) t else e` (C11 6.8.4.1). -/
  | ite (t e : Stmt)
  /-- The controlling expression of `while (c) body` (C11 6.8.5.1). -/
  | whileCond (c : Ast.Expr) (body : Stmt)
  /-- The controlling expression of `do body while (c)` (C11 6.8.5.2). -/
  | doCond (body : Stmt) (c : Ast.Expr)
  /-- The controlling expression of `for (; cond; step) body` (C11
  6.8.5.3), with the loop's record of its first clause (`ForInit`, which
  does not change what the loop does), so that the loop resumes as the
  statement it is. -/
  | forCond (cond step : Option Ast.Expr) (body : Stmt) (init : ForInit)
  /-- The step expression of a `for`, evaluated as a void expression. -/
  | forStep (cond step : Option Ast.Expr) (body : Stmt) (init : ForInit)
  /-- The value of `return e` (C11 6.8.6.4). -/
  | ret
  /-- An initialiser of the subobject at offset `off`, of type `ty`, of
  the automatic object `b` (C11 6.7.9p11, 6.8p3). -/
  | init (b : BlockId) (off : Nat) (ty : QualType)
  /-- The controlling expression of `switch (e) body` (C11 6.8.4.2). -/
  | switchCond (body : Stmt)
  -- Statement expressions (GNU; docs/C-SEMANTICS.md, *Statement expressions*).
  /-- The value of a statement expression, its last expression statement:
  it fills the hole of the enclosing expression (`Cont.stmtExpr`). -/
  | stmtVal
  -- GNU inline assembly (docs/C-SEMANTICS.md, *Inline assembly*).
  /-- Operand `i` of the `asm` statement `.asm info outs ins` (numbered
  outputs, then inputs), whose evaluations so far are `res` (`none` for
  those not evaluated yet, operand `i`'s included). Each operand is
  evaluated whole, in an order the semantics chooses
  (`Step.asmS`, `Step.asmNext`), without a sequence point between them:
  their accesses must not conflict (`Step.asmConflictUB`). -/
  | asmOp (info : AsmInfo) (outs ins : Array Ast.Expr) (res : List (Option RExpr)) (i : Nat)
  -- Bit-fields (docs/C-SEMANTICS.md, *Bit-fields*).
  /-- An initialiser of the bit-field `bf` of the structure or union at
  offset `off` of the automatic object `b` (C17 6.7.9p11, 6.8p3). -/
  | initBF (b : BlockId) (off : Nat) (bf : BitFieldLayout) (fromFloat : Bool)
  -- Variable length arrays (docs/C-SEMANTICS.md, *Variable length arrays
  -- and `alloca`*).
  /-- The size expression of a variable length array declarator (C11
  6.7.6.2p5), whose value is stored in the hidden bound object `b`, of
  type `ty` (`size_t`). -/
  | vlaBound (b : BlockId) (ty : QualType)
  /-- The size in bytes of the variable length array object `x`, which is
  then allocated with alignment `vlaAlign al` (C11 6.2.4p7). -/
  | vlaAlloc (x : String) (al : Nat)
  -- The order of an initialiser list's values (docs/C-SEMANTICS.md, *The
  -- order of an initialiser's writes*; issue #688).
  /-- The value `e` of the store at `path` of the automatic object `b` of
  type `ty`, evaluated separately from its write (C17 6.7.9p23,
  `Step.initEarly`): once evaluated it is held, between the slots `pre`
  and `post`, until its store's turn (`Step.initHoldV`). -/
  | initHold (b : BlockId) (ty : QualType) (pre : List InitSlot) (path : Array SubobjectStep) (e : Ast.Expr)
      (post : List InitSlot)
  -- Temporaries (C17 6.2.4p8; docs/C-SEMANTICS.md, c17-1544-1).
  /-- The full expression whose value `c` takes has allocated the
  objects `bs` for the results of calls returned in memory
  (`CallStep.internalMem`, `CallStep.externalMem`). Their lifetimes end
  when its evaluation ends, before `c` takes the value (`Step.tmpsEnd`),
  or, where a jump abandons it, when the activation returns (they are
  also in its base, `Cont.addBase`). -/
  | tmps (bs : List BlockId) (c : ExprCont)

/-- Add the object `b` to the temporaries of the full expression whose
value `c` takes (`ExprCont.tmps`), after the earlier ones. -/
def ExprCont.addTmp (b : BlockId) : ExprCont → ExprCont
  | .tmps bs c => .tmps (bs ++ [b]) c
  | c => .tmps [b] c

/-- Statement continuations, within one activation. -/
inductive Cont where
  /-- The end of the function body. -/
  | stop
  /-- The remaining statements of a compound statement. -/
  | seq (rest : List Stmt) (k : Cont)
  /-- Leaving a block ends the lifetimes of its automatic objects (C11
  6.2.4p6), by any exit. -/
  | endBlock (bs : List BlockId) (k : Cont)
  /-- After the body of `while (c) body`. -/
  | loopWhile (c : Ast.Expr) (body : Stmt) (k : Cont)
  /-- After the body of `do body while (c)`. -/
  | loopDo (body : Stmt) (c : Ast.Expr) (k : Cont)
  /-- After the body of `for (; cond; step) body` (with its `ForInit`, as
  `ExprCont.forCond`). -/
  | loopFor (cond step : Option Ast.Expr) (body : Stmt) (init : ForInit) (k : Cont)
  /-- The remaining initialisation steps of the automatic object `b` of
  type `ty` (the frontend's `InitStep`s, of disjoint subobjects): their
  writes are made in list order, the first first, and a store's value
  may be evaluated before the steps ahead of it (`Step.initEarly`). -/
  | initRest (b : BlockId) (ty : QualType) (steps : List InitStep) (k : Cont)
  -- The order of an initialiser list's values (docs/C-SEMANTICS.md, *The
  -- order of an initialiser's writes*; issue #688).
  /-- The remaining steps of the initialisation of the automatic object `b`
  of type `ty`, once a value has been evaluated before its store's turn
  (`Step.initHoldV`): the steps not yet taken and the stores whose values
  are held (`InitSlot`), in list order. -/
  | initSlots (b : BlockId) (ty : QualType) (slots : List InitSlot) (k : Cont)
  /-- After the body of a `switch` (C11 6.8.4.2): `break` inside it
  continues with `k` (6.8.6.3p2). -/
  | endSwitch (k : Cont)
  -- Statement expressions (GNU; docs/C-SEMANTICS.md, *Statement expressions*).
  /-- After the statements `body` of a statement expression, whose objects
  are the blocks `bs`: evaluate its value, if any (`value`, its last
  expression statement), end the blocks, and fill the hole of the
  enclosing full expression `e`, which waits, as for a call, with its own
  continuation `c` and `k`. `body` and `value` are kept while the value
  is evaluated (under `ExprCont.stmtVal`), for the jumps back into the
  statements (`Cont.seekIn`) from a statement expression inside the
  value. -/
  | stmtExpr (bs : List BlockId) (value : Option Ast.Expr) (body : List Stmt) (e : RExpr) (c : ExprCont)
      (k : Cont)

/-- The blocks whose lifetimes end when the activation returns. -/
def Cont.scopes : Cont → List BlockId
  | .stop => []
  | .seq _ k | .loopWhile _ _ k | .loopDo _ _ k | .loopFor _ _ _ _ k | .initRest _ _ _ k | .endSwitch k => k.scopes
  | .initSlots _ _ _ k => k.scopes
  | .endBlock bs k => bs ++ k.scopes
  | .stmtExpr bs _ _ _ _ k => bs ++ k.scopes

/-- `break` (C11 6.8.6.3): the blocks it leaves, and the continuation
after the innermost loop or `switch`. -/
def Cont.breakOut : Cont → Option (List BlockId × Cont)
  | .stop => none
  | .seq _ k | .initRest _ _ _ k => k.breakOut
  | .initSlots _ _ _ k => k.breakOut
  | .endBlock bs k => k.breakOut.map fun (bs', k') => (bs ++ bs', k')
  | .loopWhile _ _ k | .loopDo _ _ k | .loopFor _ _ _ _ k | .endSwitch k => some ([], k)
  | .stmtExpr bs _ _ _ _ k => k.breakOut.map fun (bs', k') => (bs ++ bs', k')

/-- `continue` (C11 6.8.6.2): the blocks it leaves, and the innermost
loop's continuation, as at the end of its body. A `switch` is no loop:
`continue` inside one continues its innermost enclosing loop. -/
def Cont.continueAt : Cont → Option (List BlockId × Cont)
  | .stop => none
  | .seq _ k | .initRest _ _ _ k | .endSwitch k => k.continueAt
  | .initSlots _ _ _ k => k.continueAt
  | .endBlock bs k => k.continueAt.map fun (bs', k') => (bs ++ bs', k')
  | k@(.loopWhile ..) | k@(.loopDo ..) | k@(.loopFor ..) => some ([], k)
  | .stmtExpr bs _ _ _ _ k => k.continueAt.map fun (bs', k') => (bs ++ bs', k')

/-! ### Jumps: `goto`, and the `case` labels of a `switch`

A jump (C11 6.8.6.1, 6.8.4.2p4) goes to a statement inside the function
body or the `switch` body (its *target*), and continues as if that
statement had been reached in order: the continuation is that of the
target's position (`seek`, `PathFrame`). On the way out, the blocks the
jump leaves end (6.2.4p6: execution of the block ends); on the way in,
the blocks it enters begin, with new instances of their objects, of
indeterminate value (6.2.4p6, 6.7.9p10: the declarations jumped over do
not run, 6.8p3); the blocks it neither leaves nor enters (those
enclosing both the jump and the target) stay, with their objects'
values. -/

/-- What a jump goes to: the statement labelled `l` (6.8.6.1), the
`case` label of the innermost `switch` whose range holds `v` (6.8.4.2p4;
a GNU range `case lo ... hi` holds `lo` to `hi`), or its `default` label
(6.8.4.2p5). -/
inductive JumpTo where
  | label (l : String)
  | case (v : Int)
  | dflt
  deriving DecidableEq, Repr

/-- The statement is the jump's target. -/
def JumpTo.hits : JumpTo → Stmt → Bool
  | .label l, .label l' _ => l == l'
  | .case v, .case lo hi _ => decide (lo ≤ v) && decide (v ≤ hi)
  | .dflt, .default _ => true
  | _, _ => false

/-- A frame of the continuation of a statement inside another, without
its blocks' objects: the rest of a compound statement, a block (with
its objects' names), the end of a loop's body, of a `switch` body. -/
inductive PathFrame where
  | seq (rest : List Stmt)
  | block (xs : List String)
  | loopWhile (c : Ast.Expr) (body : Stmt)
  | loopDo (body : Stmt) (c : Ast.Expr)
  | loopFor (cond step : Option Ast.Expr) (body : Stmt) (init : ForInit)
  | endSwitch

mutual
/-- The first target of the jump `J` inside a statement, in the order of
the source, and the frames of its continuation there, outermost first.
The `case` and `default` labels of a nested `switch` are that
`switch`'s (6.8.4.2p3), so only a `goto` looks inside one; a label is
in scope in the whole function (6.2.1p3), so a `goto` looks everywhere.
Nor inside a statement expression, which is in an expression: a jump to
a label in one comes from inside it (`Cont.seekIn`, `Step.gotoInS`); the
frontend refuses a jump into one. -/
def seek (J : JumpTo) : Stmt → Option (List PathFrame × Stmt)
  | .label l t => if J.hits (.label l t) then some ([], .label l t) else seek J t
  | .case lo hi t => if J.hits (.case lo hi t) then some ([], .case lo hi t) else seek J t
  | .default t => if J.hits (.default t) then some ([], .default t) else seek J t
  | .block xs body => (seekArr J body).map fun (fs, t) => (.block xs.toList :: fs, t)
  | .ite _ t e => (seek J t).orElse fun _ => seek J e
  | .while c b => (seek J b).map fun (fs, t) => (.loopWhile c b :: fs, t)
  | .doWhile b c => (seek J b).map fun (fs, t) => (.loopDo b c :: fs, t)
  | .for c st b i => (seek J b).map fun (fs, t) => (.loopFor c st b i :: fs, t)
  | .switch _ b => match J with
    | .label _ => (seek J b).map fun (fs, t) => (.endSwitch :: fs, t)
    | _ => none
  | _ => none

def seekArr (J : JumpTo) : Array Stmt → Option (List PathFrame × Stmt)
  | ⟨ss⟩ => seekList J ss

def seekList (J : JumpTo) : List Stmt → Option (List PathFrame × Stmt)
  | [] => none
  | s :: ss => match seek J s with
    | some (fs, t) => some (.seq ss :: fs, t)
    | none => seekList J ss
end

/-- The statement a `switch` on the value `v` jumps to in its body, and
its frames (6.8.4.2p4, p5): the `case` label whose range holds `v`, or
else the `default` label; none if there is neither (then no statement of
the body runs). The frontend has converted the `case` values to the
promoted type of the controlling expression, and the controlling
expression is promoted (6.8.4.2p5), so `v` and the labels are compared as
integers. -/
def selectCase (v : Int) (body : Stmt) : Option (List PathFrame × Stmt) :=
  (seek (.case v) body).orElse fun _ => seek .dflt body

/-- The outermost frame of an activation's continuation: the end of the
function body, whose blocks survive until the activation exits: the
parameters, the variadic register-save and
overflow areas (`CallStep.internalVa`) and `__builtin_alloca` objects
(`Cont.addBase`, added after entry). -/
def Cont.base : Cont → Cont
  | .stop => .stop
  | .endBlock bs .stop => .endBlock bs .stop
  | .seq _ k | .endBlock _ k | .loopWhile _ _ k | .loopDo _ _ k | .loopFor _ _ _ _ k | .initRest _ _ _ k
  | .endSwitch k => k.base
  | .initSlots _ _ _ k => k.base
  | .stmtExpr _ _ _ _ _ k => k.base

/-- Add the block `b` to the blocks of the outermost frame of an
activation's continuation (`Cont.base`, those of the activation), whose
lifetimes end only when the activation returns: the object of a
`__builtin_alloca` (GCC manual, *Other Builtins*: its lifetime "ends just
before the calling function returns to its caller ... even when
`__builtin_alloca` is called within a nested block"), which no `break`,
`continue`, `goto`, the end of a block or of a statement expression
frees (`Cont.breakOut`,
`Cont.continueAt` and `keptPart` keep the base; docs/C-SEMANTICS.md,
*Variable length arrays and `alloca`*). -/
def Cont.addBase (b : BlockId) : Cont → Cont
  | .stop => .stop
  | .endBlock bs .stop => .endBlock (bs ++ [b]) .stop
  | .seq rest k => .seq rest (k.addBase b)
  | .endBlock bs k => .endBlock bs (k.addBase b)
  | .loopWhile c body k => .loopWhile c body (k.addBase b)
  | .loopDo body c k => .loopDo body c (k.addBase b)
  | .loopFor c st body i k => .loopFor c st body i (k.addBase b)
  | .initRest b' ty steps k => .initRest b' ty steps (k.addBase b)
  | .initSlots b' ty slots k => .initSlots b' ty slots (k.addBase b)
  | .endSwitch k => .endSwitch (k.addBase b)
  | .stmtExpr bs v body e c k => .stmtExpr bs v body e c (k.addBase b)

/-- Remove the blocks `bs` from the outermost frame of an activation's
continuation (`Cont.base`), the inverse of `Cont.addBase` for blocks
not already there (a fresh block is not): the temporaries of a full expression whose lifetimes end with it
(`Step.tmpsEnd`), which `CallStep.internalMem` and
`CallStep.externalMem` also add there so that
a jump that abandons the full expression leaves them to the activation's
return. -/
def Cont.dropBase (bs : List BlockId) : Cont → Cont
  | .stop => .stop
  | .endBlock bs' .stop => .endBlock (bs'.filter (· ∉ bs)) .stop
  | .seq rest k => .seq rest (k.dropBase bs)
  | .endBlock bs' k => .endBlock bs' (k.dropBase bs)
  | .loopWhile c body k => .loopWhile c body (k.dropBase bs)
  | .loopDo body c k => .loopDo body c (k.dropBase bs)
  | .loopFor c st body i k => .loopFor c st body i (k.dropBase bs)
  | .initRest b' ty steps k => .initRest b' ty steps (k.dropBase bs)
  | .initSlots b' ty slots k => .initSlots b' ty slots (k.dropBase bs)
  | .endSwitch k => .endSwitch (k.dropBase bs)
  | .stmtExpr bs' v body e c k => .stmtExpr bs' v body e c (k.dropBase bs)

/-- The blocks of the objects `xs` of a block, if they are among the
blocks `keep` of the scopes the jump starts in: the block encloses the
jump, and stays. (The frontend gives every object of a function a
unique name, so the objects' blocks identify the block.) -/
def keptOf (a : Act) (keep : List BlockId) (xs : List String) : Option (List BlockId) :=
  xs.mapM fun x => match a.locals x with
    | some b => if b ∈ keep then some b else none
    | none => none

/-- The part of the path to a `goto`'s target that the jump does not
leave, on top of `k`: the blocks enclosing both the jump and the target
(whose objects are among `keep`), up to the first block the jump enters;
and the rest of the path, from that block. -/
def keptPart (a : Act) (keep : List BlockId) : List PathFrame → Cont → Cont × List PathFrame
  | [], k => (k, [])
  | .seq rest :: fs, k => keptPart a keep fs (.seq rest k)
  | .loopWhile c b :: fs, k => keptPart a keep fs (.loopWhile c b k)
  | .loopDo b c :: fs, k => keptPart a keep fs (.loopDo b c k)
  | .loopFor c st b i :: fs, k => keptPart a keep fs (.loopFor c st b i k)
  | .endSwitch :: fs, k => keptPart a keep fs (.endSwitch k)
  | .block xs :: fs, k => match keptOf a keep xs with
    | some bs => keptPart a keep fs (.endBlock bs k)
    | none => (k, .block xs :: fs)

/-- A `goto l` inside statement expressions (GNU): the innermost frame
`f` of a statement expression enclosing the jump whose statements have
the label `l`, the path to it there and its statement (`seekList`). A
jump from inside a statement expression to a label in it continues
there, as if the labelled statement had been reached in order, from the
end of the statement expression's statements (`f`) instead of the end
of the function body. The frontend gives every label of a function a
unique name (C17 6.8.1p3), and the function body's `seek` does not look
inside expressions, so a label is found by exactly one of `seek` and
`seekIn`. -/
def Cont.seekIn (l : String) : Cont → Option (List PathFrame × Stmt × Cont)
  | .stop => none
  | .seq _ k | .endBlock _ k | .loopWhile _ _ k | .loopDo _ _ k | .loopFor _ _ _ _ k | .initRest _ _ _ k
  | .endSwitch k => k.seekIn l
  | .initSlots _ _ _ k => k.seekIn l
  | f@(.stmtExpr _ _ body _ _ k) => match seekList (.label l) body with
    | some (fs, t) => some (fs, t, f)
    | none => k.seekIn l

/-- The function `f` (of the activation) shall not return (C11 6.7.4p8):
it is declared `_Noreturn`, with GCC's `noreturn` attribute or with C23's
`[[noreturn]]` (`FunctionDecl.noreturn`, merged over its unit's
declarations), or, with external linkage, so declared in another unit
of the link (the same function, 6.2.2p2). -/
def Linked.NoreturnFn (L : Linked) (f : FunctionDecl) : Prop :=
  f.noreturn = true ∨ (f.linkage = .external ∧ ∃ d ∈ L.funDecls ⟨none, f.symbol⟩, d.2.noreturn = true)

/-- Call-stack frames. -/
inductive Frame where
  /-- A caller of the units, suspended in its full expression `e` (with a
  `hole` for the callee's value). -/
  | internal (e : RExpr) (c : ExprCont) (k : Cont) (a : Act)
  /-- An external call to `f` in progress, with its arguments, what has
  happened during it so far (for its contract), its return type, and the
  suspended caller. -/
  | pending (f : String) (args : List AbiVal) (hist : List Event) (ret : QualType)
      (e : RExpr) (c : ExprCont) (k : Cont) (a : Act)
  -- GNU inline assembly (docs/C-SEMANTICS.md, *Inline assembly*).
  /-- An `asm` block of the units in progress (`Step.asmEnter`): the
  block, what it received (`Event.asm`), what has happened during it so
  far (for its contract), the objects of its memory operands, which it
  may access (`Mem.AsmOps`), the destinations of its register outputs,
  and the statement continuation of the `asm` statement. -/
  | asm (info : AsmInfo) (ins : List (Option AbiVal)) (hist : List Event) (regions : List AsmRegion)
      (dests : List (Ptr × QualType)) (k : Cont) (a : Act)

inductive State where
  /-- Executing statement `s`. -/
  | stmt (s : Stmt) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
  /-- Evaluating a full expression. -/
  | expr (e : RExpr) (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
  /-- The activation returns `v`; the blocks of `k` are still alive. -/
  | ret (v : Val) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
  /-- The environment has control. -/
  | wait (stk : List Frame) (m : Mem)
  /-- Undefined behaviour. -/
  | wrong
  /-- The environment broke its contract. -/
  | envWrong
  /-- The process has terminated (`exit`, `abort`). -/
  | halted
  /-- The program has trapped (`__builtin_trap()`): abnormal termination,
  observable as `Beh.trap`. -/
  | trapped
  /-- The units refused to go on at a handover to the environment: the
  shared bytes' fragments cannot all be resolved (`Mem.RevealShared`,
  `Step.retOutRefused`, `CallStep.placeRefused`; issue #309), or a call
  out's temporary for its result cannot be placed
  (`CallStep.placeMemRefused`). A resource
  limit, not undefined behaviour: the open and closed semantics classify
  it as a fault (`LTS.fault`), which `Safe` does not count and which
  permits only a target fault (`Beh.Improves`). -/
  | refused
  /-- Events of one evaluation step not yet in the trace, the first
  first, before the state `s` the step reached (a volatile compound
  assignment's read and write; docs/C-SEMANTICS.md, *Multi-event steps*).
  `Step.emitCons` makes them one per step, so that every step still has
  at most one event. -/
  | emit (evs : List Event) (s : State)

/-- Record an event in the history of the innermost pending external
call or `asm` block, if any (for its contract), past the frames of
internal calls above it: a volatile access in a helper that a callback
calls happens during the external call or block. -/
def recordEv : List Frame → Event → List Frame
  | .pending f args hist rt e c k a :: stk, ev => .pending f args (hist ++ [ev]) rt e c k a :: stk
  | .internal e c k a :: stk, ev => .internal e c k a :: recordEv stk ev
  | .asm info ins hist rs ds k a :: stk, ev => .asm info ins (hist ++ [ev]) rs ds k a :: stk
  | [], _ => []

/-- The environment's operations of the responses `Step.envPlaceUB` can
take (issue #309). -/
def envRespOps : Event → Option (List EnvOp)
  | .extRet _ ops | .callIn _ _ ops _ _ | .exit _ ops | .abort ops | .envStep ops => some ops
  | _ => none

/-- The response `ev`, after the trace `log`, is allowed by the contract
of the innermost pending external call, at the edition of the unit that
made the call (`Profile.std`), or `asm` block (`EnvSpec.asm`;
for a block, also by its permissions, `asmRespOK`), or, when nothing is
pending, by the top-level caller's contract (`EnvSpec.topLevel`). The
external call's and the top-level caller's contracts see the shared view
(`Mem.sharedView`) of the memory `m` each rule gives: the memory just
before the response (the waiting state's), except for a `callIn`, whose
check sees the memory after the event's operations, where its arguments
are decoded (`Step.callIn`, `EnvViolation`; for `Step.envPlaceUB`, whose
operations have no result, the memory before them), and, beside it,
the view when control last passed to the environment in the current
context (`Mem.lastView`, #699; the memory's views at the last handoffs
are not changed by the environment's operations, `Mem.EnvOps`). An
`asm` block's contract sees no memory (`AsmContract.allowed`). Every
contract sees the
trace as the projected history (`Mem.histView`, #699): each past
return's snapshot restricted to the addresses that return shared. Each
contract sees the trace, the history and the response with their layout
witnesses erased (`Event.erase`, `Event.eraseLog`), as every rule that
consults a contract gives it them. -/
def ContractOK (L : Linked) (E : EnvSpec) (log : List Event) (m : Mem) : List Frame → Event → Prop
  | .pending f args hist _ _ _ _ a :: _, ev =>
    (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log)) args (Event.eraseLog hist)
      m.lastView m.sharedView ev.erase
  | .asm info ins hist _ _ _ _ :: _, ev =>
    (E.asm info).allowed (Event.eraseLog (m.histView log)) ins (Event.eraseLog hist) ev.erase ∧ asmRespOK (asmMemory info) ev
  | [], ev => E.topLevel (Event.eraseLog (m.histView log)) m.lastView m.sharedView ev.erase
  | _, _ => True

/-- The type `void`. -/
def isVoid : CType → Bool
  | .void => true
  | _ => false

/-- A value that may be passed to a function or returned from one: not
indeterminate, and, for a pointer, not to an object whose lifetime has
ended (C11 6.2.4p2 makes its value indeterminate). Passing any other is
undefined, an explicit restriction applied alike to internal calls and
returns and to the environment boundary (`ToAbi`; docs/C-SEMANTICS.md,
*Restrictions*). -/
def Passable (m : Mem) : Val → Prop
  | .ptr p => m.LivePtr (m.norm p)
  | v => ¬ v.Indet

/-- The values of evaluated operands, with their footprints. -/
def valsOf : List RExpr → Option (List Val × List Footprint)
  | [] => some ([], [])
  | .val v fp :: ks => (valsOf ks).map fun (vs, fps) => (v :: vs, fp :: fps)
  | _ => none

/-- The exact size of the variable length array type `t` is known
(`vlaExact`, in the activation's unit). -/
def VlaSizeKnown (L : Linked) (a : Act) (m : Mem) (t : CType) : Prop :=
  ∃ P e, L.units[a.unit]? = some P ∧ vlaExact L.target P a m t = some e

/-- The size `s` computed for a variable length array of type `t` is
its exact size, at most `PTRDIFF_MAX`. The cap is a limit of the
frontend and of this model, not of C17 (lean-c-frontend `docs/AST.md`,
*Variably modified types*: a size whose product exceeds the target's
limits is undefined; its interpreter checks the same; docs/C-SEMANTICS.md,
*Variable length arrays and `alloca`*, a model choice). -/
def VlaSizeOk (L : Linked) (a : Act) (m : Mem) (t : CType) (s : Int) : Prop :=
  ∃ P e, L.units[a.unit]? = some P ∧ vlaExact L.target P a m t = some e ∧ s = e ∧ s ≤ L.target.intMax .long

/-- The operands of the node `n` that are unsequenced with each other:
all of `kids`, except that the element size of pointer arithmetic on a
pointer to a variable length array (`vmStride`) is sequenced after the
two operands before it (`Red.vmStride`, `Red.vmCompoundStride`), so it
is left out. For `++` and `--` on such a pointer (`vmPtrIncDec`) the
element size is the second and is kept, with no effect: it reads only
saved bounds, which no footprint writes (`Red.vlaBoundL` and
`Step.vlaBoundV` record no access), so it conflicts with nothing. -/
def unseqKids (n : ExprNode) (kids : List RExpr) : List RExpr :=
  if (vmStride n).isSome then kids.take 2 else kids

theorem unseqKids_getElem? {n : ExprNode} {kids : List RExpr} {i : Nat} {k : RExpr}
    (h : (unseqKids n kids)[i]? = some k) : kids[i]? = some k := by
  unfold unseqKids at h
  first
  | exact h
  | split at h
    · rw [List.getElem?_take] at h
      split at h
      · exact h
      · cases h
    · exact h

theorem KidsConflict.of_unseq {n : ExprNode} {kids : List RExpr} (h : KidsConflict (unseqKids n kids)) :
    KidsConflict kids := by
  obtain ⟨i, j, ki, kj, hij, hi, hj, hc⟩ := h
  exact ⟨i, j, ki, kj, hij, unseqKids_getElem? hi, unseqKids_getElem? hj, hc⟩

/-- Some node at an evaluable position of `e` has unsequenced operands
that have made conflicting accesses (C11 6.5p2, `KidsConflict` of
`unseqKids`): the evaluation is undefined (`Step.exprConflictUB`), and
makes no other step. -/
def ExprConflict (e : RExpr) : Prop :=
  ∃ n ty kids r' e', Plug e (.op n ty kids) r' e' ∧ KidsConflict (unseqKids n kids)

/-- A volatile access with its operands evaluated (docs/C-SEMANTICS.md,
*Volatile accesses*): the lvalue conversion of a volatile-qualified
lvalue, or a simple assignment to one, at a type with an access
(`accessOf`). Its steps are `VolStep`, which make an event; one with no
step is undefined (`Step.volUB`). A volatile access of a complex object
is not one: it has no event yet, so it is outside the domain (stuck), not
undefined (docs/C-SEMANTICS.md, *Complex types*). -/
def VolRedex (T : Target) (es : Array EnumInfo) : RExpr → Prop
  | .op (.conv .lvalue e _ _ _) _ [.loc _ _] =>
      e.ty.quals.volatile = true ∧ (accessOf T es e.ty).isSome ∧ ¬ IsCplx T e.ty.ty
  | .op (.assign l _) _ [.loc _ _, .val _ _] =>
      l.ty.quals.volatile = true ∧ (accessOf T es l.ty).isSome ∧ ¬ IsCplx T l.ty.ty
  | _ => False

/-- A function some parameter of which is a structure or union with a
volatile part (`VolIn`, with the table `cs` of its unit): binding it
would be a whole store accessing its volatile members, which no rule
makes (`BindParams.consAgg`). A call into one is outside the domain. -/
def VolAggParams (cs : Array Composite) (body : FunctionBody) : Prop :=
  ∃ q ∈ body.params.toList, (∃ c, q.var.type.ty = .composite c) ∧ (∃ c, q.incoming.ty = .composite c) ∧
    VolIn cs q.var.type

/-- A function some parameter of which is volatile-qualified. -/
def hasVolParam (body : FunctionBody) : Bool := body.params.toList.any (·.var.type.quals.volatile)

/-- The parameter `p` read through a non-volatile lvalue of its type: the
value its binding stored, read with no event. Its lvalue conversion is
marked `fromCast`, the entry-only marker (`EntryRead`): the frontend
marks only a kind a cast performs (`CastFlagOK`, `ConvKind.castable`),
never `lvalue`, and `Typed.func` refuses a body with the marker. -/
def paramRead (p : Param) : Ast.Expr :=
  let t := p.var.type
  .mk (.conv .lvalue (.mk (.var (.local p.var.name)) (.mk t.ty { t.quals with volatile := false } t.written)
      .lvalue p.var.loc) true false []) (.mk t.ty {} none) .rvalue p.var.loc

/-- The body a function with volatile parameters runs on entry: first, in
order, the initialisation of each volatile parameter with the value its
binding stored (`paramRead`), a volatile write each (`Step.initVol`),
then its body. -/
def volEntry (body : FunctionBody) : Stmt :=
  .block #[] ((body.params.toList.filterMap fun p =>
    if p.var.type.quals.volatile then some (.init p.var.name #[.store #[] (paramRead p)]) else none).toArray.push
    body.body)

section Semantics

variable (L : Linked) (E : EnvSpec)

/-- The alignment of the block of an automatic object: the frontend's,
or for an array of at least 16 bytes at least 16 (System V AMD64 ABI
§3.1.2: "a local or global array variable of length at least 16 bytes
... always has alignment of at least 16 bytes"; the frontend raises a
global array's itself, and the lowering's slots take this one). -/
def localAlign (T : Target) (cs : Array Composite) (es : Array EnumInfo) (lv : LocalVar) : Nat :=
  match lv.type.ty, objSize T cs es lv.type.ty with
  | .array _ _, some n => if 16 ≤ n then max lv.align 16 else lv.align
  | _, _ => lv.align

/-- The initialiser is a single expression for the whole object
(`struct s l = e;`, C11 6.7.9p13): one store at the empty path. -/
def wholeInit (steps : Array InitStep) : Bool :=
  match steps.toList with
  | [.store path _] => path.isEmpty
  | _ => false

/-- The initialisation steps of an object of type `ty`, as the lowering
runs them: for a structure or union, or an array of them, the zeroing of
the whole object that `Step.initAgg` makes first, then the frontend's
steps. -/
def initPre (ty : QualType) (steps : Array InitStep) : List InitStep :=
  (if holdsComp ty.ty then [.zero #[]] else []) ++ steps.toList

-- Inherited volatility in initialisation (#1498 and `volAbove`).
/-- The subobject at `path` of an object of type `ty`, of declared type
`sty` (`subobject`), is volatile only through an enclosing object
(`volAbove`: a member of a volatile structure or union has volatile
type, C17 6.5.2.3p3, and so has an element of a volatile array,
6.7.3p10), and is not complex or `nullptr_t`. It is then stored at
the volatile type (`inheritVol`). A complex or `nullptr_t` subobject
inside a volatile object keeps its declared type. A volatile complex
subobject has no successful initialisation, only the undefined one of an
indeterminate value (`Step.initVolCplxUB`), since `VolAbi` gives a
complex value no ABI value. A volatile `nullptr_t` subobject has no
initialisation rule at all (`Step.initNullptr` is for a non-volatile
one). So the store or zeroing of either is the plain write made inside
a non-volatile object, with no event (an imprecision, docs/C-SEMANTICS.md,
*Known imprecisions*). -/
def inheritsVol (cs : Array Composite) (ty : QualType) (path : List SubobjectStep) (sty : QualType) : Bool :=
  volAbove cs ty path && !sty.quals.volatile && match sty.ty with
    | .complex _ | .nullptr => false
    | _ => true

/-- The type that an initialisation step stores at: the declared type
`sty` of the subobject at `path` of an object of type `ty`, made
volatile when it is volatile through an enclosing object
(`inheritsVol`). A store at that type whose type and value `Step.initVol`
takes is a volatile write with its event, in list order (6.7.9p19), as
a declared volatile scalar's is. The qualifier is added whether or not
a write rule exists. A structure or union so made volatile has no
successful store rule (`Step.initAggV` asks for no volatile part,
`VolIn`), nor has a scalar with no access chunk (baseline x87 `long
double`, `accessOf`). -/
def inheritVol (cs : Array Composite) (ty : QualType) (path : List SubobjectStep) (sty : QualType) : QualType :=
  if inheritsVol cs ty path sty then sty.withQuals { sty.quals with volatile := true } else sty

/-- Allocate the automatic objects `xs` of a block (C11 6.2.4p6: each
entry creates new instances, with indeterminate values, 6.7.9p10; for
placement, see `Mem.Consistent`, `Proof.CStep.alloc_consistent` and
`Step.blockUB`, issue #309; for each block's alignment, see
`localAlign` (an object's `const` and volatile bits are its type's,
`Block.ConstAt`, `Block.VolatileAt`); an object in
C17 6.3.2.1p2's case is `register`-like, `regLikeIn`, which gives the
condition, `Block.regLike`). -/
inductive AllocLocals : Act → Mem → List String → Act → Mem → List BlockId → Prop
  | nil {a m} : AllocLocals a m [] a m []
  | cons {a m x xs lv n a' m' bs} : a.localVar x = some lv → objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some n →
      (∃ pl, Mem.Consistent (m.alloc n (localAlign L.target (L.comps a.unit) (L.enums a.unit) lv) (L.declTy a.unit lv.type) (.object true) .unit (regLikeIn a.body lv)).1 pl) →
      AllocLocals (a.bind x (m.alloc n (localAlign L.target (L.comps a.unit) (L.enums a.unit) lv) (L.declTy a.unit lv.type) (.object true) .unit (regLikeIn a.body lv)).2)
        (m.alloc n (localAlign L.target (L.comps a.unit) (L.enums a.unit) lv) (L.declTy a.unit lv.type) (.object true) .unit (regLikeIn a.body lv)).1 xs a' m' bs →
      AllocLocals a m (x :: xs) a' m' ((m.alloc n (localAlign L.target (L.comps a.unit) (L.enums a.unit) lv) (L.declTy a.unit lv.type) (.object true) .unit (regLikeIn a.body lv)).2 :: bs)

/-- A jump enters the frames `fs` (outermost first) on top of `k`, the
continuation of the construct it jumps into: every block on the way in
begins, with new instances of its objects, of indeterminate value (C11
6.2.4p6, 6.7.9p10: the declarations jumped over do not run, 6.8p3), as
`AllocLocals` allocates them on entry in order. -/
inductive Enter : Act → Mem → List PathFrame → Cont → Act → Mem → Cont → Prop
  | nil {a m k} : Enter a m [] k a m k
  | seq {a m rest fs k a' m' k'} : Enter a m fs (.seq rest k) a' m' k' → Enter a m (.seq rest :: fs) k a' m' k'
  | loopWhile {a m c b fs k a' m' k'} : Enter a m fs (.loopWhile c b k) a' m' k' →
      Enter a m (.loopWhile c b :: fs) k a' m' k'
  | loopDo {a m b c fs k a' m' k'} : Enter a m fs (.loopDo b c k) a' m' k' → Enter a m (.loopDo b c :: fs) k a' m' k'
  | loopFor {a m c st b i fs k a' m' k'} : Enter a m fs (.loopFor c st b i k) a' m' k' →
      Enter a m (.loopFor c st b i :: fs) k a' m' k'
  | endSwitch {a m fs k a' m' k'} : Enter a m fs (.endSwitch k) a' m' k' → Enter a m (.endSwitch :: fs) k a' m' k'
  | block {a m xs fs k a₁ m₁ bs a' m' k'} : AllocLocals L a m xs a₁ m₁ bs → Enter a₁ m₁ fs (.endBlock bs k) a' m' k' →
      Enter a m (.block xs :: fs) k a' m' k'

/-- The objects of the blocks on the path `fs` are objects of the
activation with a size: a jump that cannot enter them is undefined, as
`Step.blockUB` is, not stuck. -/
def PathSized (L : Linked) (a : Act) (fs : List PathFrame) : Prop :=
  ∀ xs, PathFrame.block xs ∈ fs → ∀ x ∈ xs, ∃ lv, a.localVar x = some lv ∧
    (objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty).isSome

/-- The value a parameter holds on entry (C11 6.9.1p10): the argument,
of the type the caller passes (`Param.incoming`), converted as if by
assignment to the parameter's declared type (6.5.16.1p2, `convInt`). The
two types differ only for a K&R definition, whose arguments are promoted
(6.5.2.2p6): `int f(b) _Bool b;` called with 2 holds 1 in `b`. For a
prototyped definition the value is already of the declared type, which
the conversion leaves unchanged. A K&R `float` parameter, whose argument
is promoted to `double`, is converted relationally instead
(`BindParams.consFlt`). An atomic K&R parameter converts as its
non-atomic type does (6.2.5p27, 6.5.16.1p2: the right operand of an
assignment is converted to the type of the left operand after lvalue
conversion, which drops `_Atomic`): `int f(b) _Atomic _Bool b;` called
with 2 also holds 1, whether the incoming type is `int` or, as the
frontend records it since lean-c-frontend#143, `_Atomic int` (the base
promoted, the qualifier kept). A parameter of a complete enumerated type
of the callee's unit's enum table `es` converts to its compatible integer
type (C17 6.7.2.2p4, `enumKind`), from the promoted integer type a K&R
definition receives (`void f(e) enum H e;`, `enum H` a packed
enumeration compatible with `unsigned short`, called with 65537 holds 1)
or from the enumerated
type itself (a prototyped definition, whose argument is already of that
type, unchanged). An atomic enumerated parameter has no access
(`chunkOf`), so no rule binds it (`EnumParams`), and needs no case here. -/
def entryVal (T : Target) (es : Array EnumInfo) (inc decl : CType) (v : Val) : Val :=
  match inc, decl, v with
  | .int _, .int k, .int x => .int (convInt T k x)
  | .int _, .atomic (.int k) _ _, .int x => .int (convInt T k x)
  | .atomic (.int _) _ _, .atomic (.int k) _ _, .int x => .int (convInt T k x)
  | .int _, .enum e, .int x | .enum _, .enum e, .int x =>
    match enumKind es e with
    | some k => .int (convInt T k x)
    | none => .int x
  | _, _, v => v

/-- Allocate the parameters of a function and store the arguments in
them (C11 6.9.1p10: each parameter is an automatic object, assigned the
value of its argument on entry, `entryVal`; the assignment initialises
it, so a `const` parameter, read-only afterwards by its type (`Block.ConstAt`), is
assigned too; a `volatile` one's bits are volatile by its type
(`Block.VolatileAt`); a
parameter is never `register`-like, `regLikeIn`: its argument
initialises it on entry, even where the argument's representation
carries indeterminate bytes). A parameter of enumerated type is stored
with its compatible integer type's chunk (`chunkOf`, `accessOf`), read in
the enum table of the callee's unit (`L.enums a.unit`, never the
caller's: enum indices are per unit); one with no chunk (`bool`-backed,
bit-precise, incomplete, or atomic) is bound by no rule (`EnumParams`). -/
inductive BindParams : Act → Mem → List Param → List Val → Act → Mem → List BlockId → Prop
  | nil {a m} : BindParams a m [] [] a m []
  | cons {a m p ps v vs n c al m₂ a' m' bs} : sizeOf L.target (L.enums a.unit) p.var.type.ty = some n →
      accessOf L.target (L.enums a.unit) p.var.type = some (c, al) →
      (∃ pl, Mem.Consistent (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).1 pl) →
      (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).1.Initialise c al
        (.blk (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).2 0 .whole)
        (entryVal L.target (L.enums a.unit) p.incoming.ty p.var.type.ty v) (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).2 0 m₂ →
      BindParams (a.bind p.var.name (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).2) m₂ ps vs a' m' bs →
      BindParams a m (p :: ps) (v :: vs) a' m' ((m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).2 :: bs)
  /-- As `cons`, for a parameter whose declared floating type is not the
  floating type its argument is passed as: a K&R `float` parameter, whose
  argument is a `double` (promoted by a call without a prototype,
  6.5.2.2p6, or converted to the `double` of a compatible prototype,
  6.5.2.2p7, 6.7.6.3p15). The argument is converted as if by assignment
  (6.9.1p10, 6.5.16.1p2, 6.3.1.5): any result the C view permits
  (`FltConv`, rounding to nearest), an `_Atomic float` parameter
  included, which converts as its non-atomic type does (6.5.16.1p2).
  `cons` stores the unconverted value,
  which a `float` object cannot hold (`Mem.encode`), so it never applies
  to such a parameter. The parameter's `fenvAccess` flag is ignored, as
  for every floating operation: a conversion in the scope of `#pragma
  STDC FENV_ACCESS ON` is refused by the intake (`slice.fenv`), and the
  dialect has the default environment (docs/PROFILE.md). -/
  | consFlt {a m p ps v vs n c al m₂ a' m' bs fk₁ fk₂ f₁ f₂ v'} : sizeOf L.target (L.enums a.unit) p.var.type.ty = some n →
      accessOf L.target (L.enums a.unit) p.var.type = some (c, al) →
      (∃ pl, Mem.Consistent (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).1 pl) →
      p.incoming.ty.nonAtomic = .float fk₁ → p.var.type.ty.nonAtomic = .float fk₂ → fk₁ ≠ fk₂ →
      fltFmt L.target fk₁ = some f₁ → fltFmt L.target fk₂ = some f₂ → FltConv f₁ f₂ v v' →
      (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).1.Initialise c al
        (.blk (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).2 0 .whole)
        v' (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).2 0 m₂ →
      BindParams (a.bind p.var.name (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).2) m₂ ps vs a' m' bs →
      BindParams a m (p :: ps) (v :: vs) a' m' ((m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).2 :: bs)
  /-- A structure or union parameter (milestone 4, the ABI step): its
  object holds the argument's bytes, its padding bytes taking unspecified
  values (`PadStore`, 6.2.6.1p6; `Mem.InitAgg`). The parameter is
  assigned the argument (6.5.2.2p4), a whole store, which for a structure
  or union with a volatile part (`VolIn`) would access its volatile
  members: no rule binds one (`VolAggParams`: outside the domain, not
  undefined). An empty structure (a GNU extension; C17 6.7.2.1p8 makes
  one undefined) is left out. -/
  | consAgg {a m p ps c bs ws vs n m₂ a' m' bs'} : p.var.type.ty = .composite c →
      ¬ VolIn (L.comps a.unit) p.var.type →
      objSize L.target (L.comps a.unit) (L.enums a.unit) p.var.type.ty = some n → 0 < n →
      (∃ pl, Mem.Consistent (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).1 pl) →
      PadStore L.target (L.comps a.unit) (L.enums a.unit) p.var.type.ty bs ws →
      (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).1.InitAgg n p.var.align
        (.blk (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).2 0 .whole) ws (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).2 0 m₂ →
      BindParams (a.bind p.var.name (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).2) m₂ ps vs a' m' bs' →
      BindParams a m (p :: ps) (.agg bs :: vs) a' m' ((m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).2 :: bs')

/-- Every structure or union type among `ts` has a known padding layout
(`LaidOut`, with the unit's table `cs`). A value of a structure or union
type without one is stored whole by no rule (`PadStore`): the undefined
behaviour rules whose failure such a store could cause (`Step.callUB`,
`Step.callInUB`, `Step.initAggUB`, `Step.retOutUB`, `AggNodeIn`) leave
those types out, which are outside the domain instead. -/
def AggsLaidOut (T : Target) (cs : Array Composite) (es : Array EnumInfo) (ts : List CType) : Prop :=
  ∀ t ∈ ts, ∀ c, t = .composite c → LaidOut T cs es t

/-- The activation of a definition, before its parameters are bound. -/
def Act.start (u : Nat) (d : FunctionDecl) (body : FunctionBody) : Act :=
  { unit := u, fn := d, body, locals := fun _ => none, va := none }

/-- The activation of a definition a call in starts, before its
parameters are bound, with the result object `dest` the call provided
(`InArgs`; `none` unless the result is returned in memory). -/
def Act.startIn (u : Nat) (d : FunctionDecl) (body : FunctionBody) (dest : Option Ptr) : Act :=
  { Act.start u d body with resDest := dest }

/-- **The arguments of a call in** to the definition `d` of unit `u`
with body `body`, read in memory `m`: the memory `m₂` and values `vs`
its parameters bind, and the result object `dest` the caller provided.
For a result not returned in memory (`retInMem`) the arguments are the
parameters' (`scalar`, no `dest`); for one that is (`mem`, psABI
§3.2.3), the first is the INTEGER address of the caller's space for the
result, and the parameters' follow. Sketch; the constructors are
normative. A call in of the right shapes (`CallInShape`) whose
operations take place (`Mem.EnvOps`) and that has no `InArgs` in the
memory after them is the environment's violation (`EnvViolation`); for
operations that fail at placement, see `EnvRespOK`. docs/TRUST.md has the obligations the
semantics does not check. `mem`'s `Block.VolBits` premise is a restriction of
the model on the foreign caller. -/
inductive InArgs (m : Mem) (u : Nat) (d : FunctionDecl) (body : FunctionBody) :
    List AbiVal → Mem → List Val → Option Ptr → Prop
  | scalar {args m₂ vs} : retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false →
      OfAbiList L.target (L.comps u) (L.enums u) m (body.params.toList.map (·.incoming.ty.nonAtomic)) args m₂ vs →
      InArgs m u d body args m₂ vs none
  | mem {a args m₀ p n al b off blk m₂ vs} : retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = true →
      OfAbi L.target (L.comps u) (L.enums u) m (.pointer d.type.ret) a m₀ (.ptr p) →
      objSize L.target (L.comps u) (L.enums u) d.type.ret.ty = some n → objAlign L.target (L.comps u) (L.enums u) d.type.ret.ty = some al →
      Mem.Resolve m₀ (m₀.norm p) n al b off → m₀.blocks b = some blk → blk.WritableBytes off n → ¬ blk.VolBits off n (fun _ => 255) →
      OfAbiList L.target (L.comps u) (L.enums u) m₀ (body.params.toList.map (·.incoming.ty.nonAtomic)) args m₂ vs →
      InArgs m u d body (a :: args) m₂ vs (some p)

/-- **The arguments of a call in decode** in memory `m`: `InArgs`
without the lookup of the result object, which the call in's own
operations may announce. It is what `EnvRespOK` asks of a call in. -/
def InArgsDecode (m : Mem) (u : Nat) (d : FunctionDecl) (body : FunctionBody) (args : List AbiVal) : Prop :=
  if retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty then
    ∃ a args' m₀ p m₂ vs, args = a :: args' ∧ OfAbi L.target (L.comps u) (L.enums u) m (.pointer d.type.ret) a m₀ (.ptr p) ∧
      OfAbiList L.target (L.comps u) (L.enums u) m₀ (body.params.toList.map (·.incoming.ty.nonAtomic)) args' m₂ vs
  else ∃ m₂ vs, OfAbiList L.target (L.comps u) (L.enums u) m (body.params.toList.map (·.incoming.ty.nonAtomic)) args m₂ vs

/-- The shapes of the arguments a call in to `d` (of unit `u`, with body
`body`) takes: an INTEGER address of 64 bits first for a result returned
in memory (`retInMem`, `InArgs.mem`), then one per parameter its body
binds (`tyShape` of `Param.incoming`'s type, made non-atomic). -/
def inShapes (u : Nat) (d : FunctionDecl) (body : FunctionBody) : List (Option AbiShape) :=
  (if retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty then [some (.int 64)] else []) ++
    body.params.toList.map (fun p => tyShape L.target (L.comps u) (L.enums u) p.incoming.ty.nonAtomic)

/-- A value returned to the environment, as an ABI value (`none` for a
`void` function). A non-`void` function that reached its closing `}`
returns no value (`.void`, `Step.nullStop`): the environment receives
bits of the right width that mean nothing, any of them (C11 6.9.1p12:
only a use of the value by the caller is undefined). -/
inductive ToAbiRet (cs : Array Composite) (es : Array EnumInfo) : Mem → CType → Val → Mem → Option AbiVal → Prop
  | void {m v} : ToAbiRet cs es m .void v m none
  | val {m t v m' a} : ToAbi L.target cs es m t v m' a → ToAbiRet cs es m t v m' (some a)
  | missing {m t w} {a : BitVec w} : isVoid t = false → abiWidth L.target t = some w →
      ToAbiRet cs es m t .void m (some (.mk w a))
  /-- As `missing`, for a `float` or `double` function: any bits of the
  SSE class. -/
  | missingFlt {m k f} {a : BitVec (8 * f.bytes)} : abiFmt L.target k = some f →
      ToAbiRet cs es m (.float k) .void m (some (.sse (8 * f.bytes) a))
  /-- The missing value of a structure or union function (milestone 4,
  the ABI step): any bytes, as many as its size in the unit's table
  `cs`. -/
  | missingAgg {m c} {bs : List (BitVec 8)} : objSize L.target cs es (.composite c) = some bs.length →
      ToAbiRet cs es m (.composite c) .void m (some (.agg bs))
  -- Enumerated types at the boundary (enum-abi).
  /-- As `missing`, for a function of the enumerated type of entry `e` of
  the unit's enum table `es`: any bits of the width of its compatible
  integer type (`ToAbi.enum`, C17 6.7.2.2p4), the entry complete. -/
  | missingEnum {m e info w} {a : BitVec w} : es[e]? = some info → info.complete = true →
      abiWidth L.target (.int info.compatible) = some w →
      ToAbiRet cs es m (.enum e) .void m (some (.mk w a))

/-- The value an external function returns, as a unit value (`cs`: the
table of the calling unit). -/
inductive OfAbiRet (cs : Array Composite) (es : Array EnumInfo) : Mem → CType → Option AbiVal → Mem → Val → Prop
  | void {m} : OfAbiRet cs es m .void none m .void
  | val {m t a m' v} : OfAbi L.target cs es m t a m' v → OfAbiRet cs es m t (some a) m' v

/-- The memory after the return of a call out whose result buffer is
`p` (`Act.outDest`, a call with a result in memory): the environment may
no longer write the buffer (`Block.envNoWrite`; Quake Q5 PR C2, F2),
which stays shared, so the environment may still read it while it is
live: until the end of the full expression frees it (`Step.tmpsEnd`),
or, where a jump abandons the full expression, until the caller's
activation returns. Unchanged for a call with no buffer. -/
def Mem.endEnvWrite (m : Mem) : Option Ptr → Mem
  | some (.blk b _ _) =>
    { m with blocks := fun b' => if b' = b then (m.blocks b').map ({ · with envNoWrite := true }) else m.blocks b' }
  | _ => m

/-- `m` with every block's mark that the environment may no longer write
it erased (`Block.envNoWrite`, `Mem.endEnvWrite`). Used only for the
"no execution of the operations completes" premise of the environment's
placement fallback (`Step.envPlaceUB`, and `EnvPlaceStep`, which
classifies its steps): with the mark, a write of a returned call out's
result buffer is not permitted (`Mem.EnvBadOps`, which `EnvViolation`
then classifies with the checks of the response's own event), and the
mark must not also turn a response whose only completing execution
writes that buffer into the program's undefined behaviour (Quake Q5 PR
C2, F2). -/
def Mem.eraseEnvMarks (m : Mem) : Mem :=
  { m with blocks := fun b => (m.blocks b).map ({ · with envNoWrite := false }) }

/-- **The value an external call returns** to the activation `a` that
made it, with result type `rt`, read in `m` (giving `m₂`). A structure
result returned in memory (`retInMem`) is read from the temporary the
call passed (`a.outDest`, `CallStep.externalMem`), which the return does
not free: it lives on until the end of the containing full expression
(`ExprCont.tmps`, `Step.tmpsEnd`), or, where a jump abandons that, the
caller's return (`Cont.addBase`); the result `r` must be INTEGER bits of 64, whose value is not read. Any
other is `OfAbiRet`'s. -/
def ExtRetVal (m : Mem) (a : Act) (rt : QualType) (r : Option AbiVal) (m₂ : Mem) (v : Val) : Prop :=
  if retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty then
    (∃ w, r = some (.mk 64 w)) ∧
    ∃ p n al b off bs, a.outDest = some p ∧ objSize L.target (L.comps a.unit) (L.enums a.unit) rt.ty = some n ∧
      objAlign L.target (L.comps a.unit) (L.enums a.unit) rt.ty = some al ∧ Mem.LoadAgg m n al p b off m₂ bs ∧
      v = .agg bs
  else OfAbiRet L (L.comps a.unit) (L.enums a.unit) m rt.ty.nonAtomic r m₂ v

/-- A call from unit `u` through the function type `fty`, with arguments
of types `argTys` and values `vs`, to a function the environment defines,
of type `t` read in the table of unit `u'` (the definition's home unit,
`ExtDefOK`): the types
are compatible (C11 6.5.2.2p9), and if `t` has a prototype, the arguments
agree with its parameters (6.5.2.2p6; implied when `fty` has one too),
with the exceptions of 6.5.2.2p6 when `fty` has no prototype and the
definition is old-style (`knr`: `t` is then the prototype of its promoted
parameter types), as for a K&R definition of the units
(`CallStep.internal`). -/
def ExtTypeOK (L : Linked) (u u' : Nat) (fty : FunType) (argTys : List CType) (vs : List Val) (t : FunType)
    (knr : Bool) : Prop :=
  L.CompatTy u' u (.function t) (.function fty) ∧
    (t.prototyped = true →
      ArgsOK L.target (L.CompatTy u u') (!fty.prototyped && knr) t.variadic argTys (t.params.map (·.ty.nonAtomic)) vs)

/-- A return or parameter type `t` of a function definition, read in
the composite and enumeration tables `cs` and `es`, is complete if it is
a structure, union or enumerated type, or an atomic version of one
(C17 6.9.1p3, 6.7.6.3p4, 6.2.5p27; a pointer
to an incomplete one is complete, and so is `void` as a result). -/
def byValComplete (cs : Array Composite) (es : Array EnumInfo) : CType → Bool
  | .composite c => (compSize cs c).isSome
  | .enum e => es[e]?.any (·.complete)
  -- Atomics: an atomic type is complete when its base is (6.2.5p27: the
  -- atomic version of an incomplete type is incomplete too).
  | .atomic b _ _ => byValComplete cs es b
  | _ => true

/-- The call from unit `u` through `fty` of the environment's function
`sym` matches the function's definition: its type `t`, and whether it is
old-style (`knr`), are the ones its contract gives, if any (otherwise
some type, the environment's choice; the call is then checked as for an
old-style definition whatever `knr` is, `ExtCallOK`),
every declaration of `sym` in the units is compatible with `t` (C11
6.2.7p2), and the call is checked against `t` itself (6.5.2.2p6, p9;
`ExtTypeOK`). The environment's definition belongs to no unit, so its
type has no composite table of its own: `t` is read in the table of a
unit `h` of the linked program, its home, which the first call also
chooses (a model choice). Each unit's declaration is compared with `t`
across the two tables (`Linked.CompatTy d.1 h`), as two units'
declarations are (6.2.7p1): `struct S` may have different entries in
different units. A contract that gives the type gives its home too, so
the call cannot read it in another table. A structure, union or enumerated
type that a definition returns or takes by value is complete in its home's table
(C17 6.9.1p3, 6.7.6.3p4; `byValComplete`): with a home that only
declares `struct S`, `int f(struct S)` is no definition.
Compatibility is not transitive, so the call is not checked against the declarations: `int f(int (*)[]) { ... }` declared as
`int f(int (*)[2]);` may be called through `int (*)(int (*)[3])`. A
definition has a definite parameter list, so `t` has a prototype: for a
K&R definition, that of its promoted parameter types, which is what
6.7.6.3p15 compares a declaration with (`Contract.type`). A call
without a prototype to an old-style definition keeps the exceptions of
6.5.2.2p6: `f(1u)` for `int f(x) int x; { ... }` defined by the
environment. The definition is the environment's, fixed for the whole
execution and read in one home: the first call chooses the home, which
every later call keeps, and each call chooses `t` (`ExtDefOK`) such that
it matches that call and every earlier call of `sym` (`ExtDefAgrees`,
`Mem.extCalls`, recorded by `CallStep.external`). Re-choosing `t` at
each call is equivalent to one `t` for the execution: the last call's
`t` matches every call. -/
def ExtDefOK (L : Linked) (E : EnvSpec) (sym : String) (h : Nat) (t : FunType) (knr : Bool) : Prop :=
  h < L.units.length ∧ t.prototyped = true ∧
    (t.ret :: t.params).all (fun q => byValComplete (L.comps h) (L.enums h) q.ty) ∧
    (∀ h' t', (E.contract sym).type = some (h', t') → h = h' ∧ t = t' ∧ knr = (E.contract sym).knr) ∧
    (∀ d ∈ L.funDecls ⟨none, sym⟩, L.CompatTy d.1 h (.function d.2.type) (.function t))

/-- The definition `t` of `sym` (old-style if `knr`), read in the table
of the unit `h`, agrees with the execution's earlier calls of `sym`, if
any (`Mem.extCalls`): `h` is the home the first call chose, and every
earlier call matches `t` as the call itself must (`ExtTypeOK`). The
environment defines each function once, so with only `int f();`
declared, `f()` and then `f(1)` cannot both be defined (C17 6.5.2.2p6):
no definition matches both. Only what the calls and the declarations
fix is fixed: with `void f(void (*)(void));` declared and the
environment's `void f(void (*p)()) { }`, a call passing a `void
(*)(void)` and a later one through `void (*)(void (*)(int))` are both
defined, by that definition, though a first choice of `void (void
(*)(void))` would not match the second (docs/C-SEMANTICS.md
c17-1356-1). The home is kept, so `t`'s structure types keep their
meaning: with only `int f();` declared, `f(s)` from unit 0 and `f(t)`
from unit 1 for incompatible `struct S s` and `struct T t` that have
the same entry in their units' tables cannot both be defined. -/
def ExtDefAgrees (L : Linked) (E : EnvSpec) (m : Mem) (sym : String) (h : Nat) (t : FunType)
    (knr : Bool) : Prop :=
  ∀ r, m.extCalls sym = some r → r.1 = h ∧
    ∀ c ∈ r.2, ExtTypeOK L c.unit h c.fty c.argTys c.vals t (knr || (E.contract sym).type.isNone)

/-- Record a call of the environment's function `sym`, whose home is
`h` (`ExtDefAgrees`): the first call records it, a later one keeps it. -/
def Mem.recordExt (m : Mem) (sym : String) (h : Nat) (c : ExtCall) : Mem :=
  { m with extCalls := fun g =>
      if g = sym then some (h, c :: ((m.extCalls g).map (·.2)).getD []) else m.extCalls g }

/-- The call from unit `u` through `fty` of the environment's function
`sym`, whose definition is `t` (old-style if `knr`) read in the table of
its home unit `h`, which matches this call and every earlier one
(`ExtDefAgrees`). Without a contract type the calls are checked as for
an old-style definition (the exceptions of 6.5.2.2p6 for a call without
a prototype), whatever `knr` is: the exceptions only add definedness,
so a first call through a prototype cannot leave a later call without
one, defined for an actual old-style definition, without a witness
(more defined than C17 when the actual definition has a prototype;
docs/C-SEMANTICS.md c17-46). -/
def ExtCallOK (L : Linked) (E : EnvSpec) (m : Mem) (u : Nat) (sym : String) (fty : FunType) (argTys : List CType)
    (vs : List Val) (h : Nat) (t : FunType) (knr : Bool) : Prop :=
  ExtDefOK L E sym h t knr ∧ ExtDefAgrees L E m sym h t knr ∧
    ExtTypeOK L u h fty argTys vs t (knr || (E.contract sym).type.isNone)

/-- The bytes of the structure and union arguments among `vs`, whose
pointer fragments a call exposes when it converts them (`ToAbi.agg`,
`Mem.ExposeFrags`). -/
def argFrags : List Val → List AByte
  | [] => []
  | .agg bs :: vs => bs ++ argFrags vs
  | _ :: vs => argFrags vs

open Classical in
/-- The bytes of the structure and union arguments among `vs`, of the
types `ts`, whose pointer fragments the completions' exposure exposes:
the abstract bytes of a laid-out type (`LaidOut`) but its padding
(`PadAt`), which `PadStore` makes integer bytes, so that the exposure
and the conversion (`ToAbi.agg`) agree in exposing no pointer fragment
in padding (C17 6.2.6.1p6, 6.5.2.2p4). A kept byte is the abstract
byte, which the filter does not convert: a `.undef` stays, though
`AbiBytes` passes it as some integer byte. A type with no layout
here contributes all its bytes, as `argFrags` does: where the padding is
not known none is left out of the exposure (whether the exposure and
the sharing then succeed is `ExposeFrags`' and `ExposeClosure`'s; such a
call is outside the domain, `CallUBGuard`, where `CallReady` holds,
among its premises a compatible callee and `ExtPreOK`; otherwise
`Step.callUB` may apply). -/
noncomputable def argFragsAt (T : LeanCFrontend.Target) (cs : Array LeanCFrontend.Ast.Composite) (es : Array LeanCFrontend.Ast.EnumInfo) :
    List CType → List Val → List AByte
  | t :: ts, .agg bs :: vs =>
      bs.zipIdx.filterMap (fun xi => if LaidOut T cs es t ∧ PadAt T cs es t xi.2 then none else some xi.1) ++
        argFragsAt T cs es ts vs
  | _ :: ts, _ :: vs => argFragsAt T cs es ts vs
  | _, _ => []

/-- The precondition of the contract of the environment's function
`sym` holds for a call from unit `u₀` with arguments `vs` in `m`, as the
calls that `CallStep.external` cannot make judge it (`FltCallOut`,
`CallReady`): after the pointer fragments in the arguments' bytes are
exposed (`argFrags`, as `ToAbi.agg` exposes them; here also those in
padding) and the arguments' blocks are shared, at every outcome that
exposure and sharing may choose (`ExposeFrags`, `ExposeClosure`), as
`Step.callPreUB` makes the call undefined at each placement at which it
fails. The shared bytes' fragments are resolved first
(`Mem.RevealShared`) and the arguments, of the types `ts`, presented by
`Mem.argViewsAt`, as `CallStep.external` presents them. Where no
outcome resolves (no `Mem.RevealShared`) but the exposure and sharing
hold with some addresses chosen that could be a placement but for the
bound (`Mem.withAddrs`, `Mem.ShapeAddrs`), the exposure there leaving
the fragments in known padding alone, which the conversion replaces
(`argFragsAt`, `PadStore`), the
precondition is judged at the completions of the view and of the
arguments instead (#1132, as `ExtPreSome`): it must hold at some
completion (`Mem.viewCompletion`, `Mem.argViewsFill`) of some such
outcome, and fails, undefined, only if it fails at every one. -/
def ExtPreOK (log : List Event) (u₀ : Nat) (sym : String) (m : Mem) (ts : List CType) (vs : List Val) : Prop :=
  (∀ m₁ m₂ m₃, m.ExposeFrags (argFrags vs) m₁ → m₁.ExposeClosure vs m₂ → m₂.RevealShared m₃ →
    (E.contract sym).pre (L.profile u₀).std (Event.eraseLog (m₃.histView log))
      (m₃.argViewsAt L.target (L.comps u₀) (L.enums u₀) ts vs) m₃.sharedView) ∧
  ((∃ f m₁ m₂, m.ShapeAddrs f ∧ (m.withAddrs f).ExposeFrags (argFragsAt L.target (L.comps u₀) (L.enums u₀) ts vs) m₁ ∧
      m₁.ExposeClosure vs m₂) →
    (¬ ∃ m₁ m₂ m₃, m.ExposeFrags (argFrags vs) m₁ ∧ m₁.ExposeClosure vs m₂ ∧ m₂.RevealShared m₃) →
    ∃ f m₁ m₂ c d, m.ShapeAddrs f ∧ (m.withAddrs f).ExposeFrags (argFragsAt L.target (L.comps u₀) (L.enums u₀) ts vs) m₁ ∧
      m₁.ExposeClosure vs m₂ ∧
      (E.contract sym).pre (L.profile u₀).std (Event.eraseLog (m₂.histView log))
        (m₂.argViewsFill L.target (L.comps u₀) (L.enums u₀) d ts vs) (m₂.viewCompletion c))

/-- **The preparation of a call out** (`CallStep.external`) from unit
`u₀` in `m`, with the arguments `vs` of the types `ts`: they become ABI
values (`ToAbiList`), what they reach is shared (`ExposeClosure`), and
the shared bytes' fragments are resolved (`Mem.RevealShared`). -/
def ExtPrep (u₀ : Nat) (m : Mem) (ts : List CType) (vs : List Val) : Prop :=
  ∃ m₁ abis m₂ m₃, ToAbiList L.target (L.comps u₀) (L.enums u₀) m (ts.zip vs) m₁ abis ∧ abis.length = vs.length ∧
    m₁.ExposeClosure vs m₂ ∧ m₂.RevealShared m₃

/-- **The placement-free shape of `ExtPrep`** (#1132): the conversion
and the sharing at `m` with some addresses recorded (`Mem.withAddrs`),
a choice that could be a placement but for the bound
(`Mem.ShapeAddrs`); where it gives every block they reveal an address
and what they reach is finite, only the operands can make them fail. Of
the calls that
`CallStep.external` would otherwise make, one with no shape is
undefined (`Step.callUB`), and one whose shape holds but whose
preparation at `m` does not is refused where its contract's
precondition holds at some completion (`ExtPreSome`,
`CallStep.placeRefused`) and undefined where it fails at every one
(`Step.callPreCompUB`). -/
def ExtPrepShape (u₀ : Nat) (m : Mem) (ts : List CType) (vs : List Val) : Prop :=
  ∃ f m₁ abis m₂, m.ShapeAddrs f ∧ ToAbiList L.target (L.comps u₀) (L.enums u₀) (m.withAddrs f) (ts.zip vs) m₁ abis ∧
    abis.length = vs.length ∧ m₁.ExposeClosure vs m₂

/-- **The precondition of `sym`'s contract holds at some completion**
(#1132): at some shape of the call's preparation (`ExtPrepShape`, at
addresses that could be a placement, `Mem.ShapeAddrs`), with some
completion of the arguments (`Mem.argViewsFill`: as `Mem.argViewsAt`
presents them there, each aggregate byte the conversion may pass as any
byte given some value; #1294 round 4) and of the shared view
(`Mem.viewCompletion`: it agrees with the shared view of the memory
after sharing, `m₂`, on every resolved byte, and gives each unresolved
one some value). A call whose preparation
fails for want of a placement is refused where this holds
(`CallStep.placeRefused`) and undefined where it does not
(`Step.callPreCompUB`). -/
def ExtPreSome (log : List Event) (u₀ : Nat) (sym : String) (m : Mem) (ts : List CType) (vs : List Val) : Prop :=
  ∃ f m₁ abis m₂ c d, m.ShapeAddrs f ∧ ToAbiList L.target (L.comps u₀) (L.enums u₀) (m.withAddrs f) (ts.zip vs) m₁ abis ∧
    abis.length = vs.length ∧ m₁.ExposeClosure vs m₂ ∧
    (E.contract sym).pre (L.profile u₀).std (Event.eraseLog (m₂.histView log))
      (m₂.argViewsFill L.target (L.comps u₀) (L.enums u₀) d ts vs) (m₂.viewCompletion c)

/-- The calls outside the domain because they pass a floating value
where no rule can, so they have no undefined behaviour rule
(`Step.callUB`): the callee is a function of the environment and an
argument or the result is a `long double` (`noAbiTy`: it has no ABI
value), called from unit `u₀` as `CallStep.external` would call it but
for the floating value (no conflicting operands, every argument
passable and not the missing value of a non-`void` function that fell
off its end, compatible types and agreeing arguments, and its
contract's precondition). A call that is undefined for one of those
reasons is not one of them: `((int (*)(long double))g)(1.0L)` is
undefined for `int g(int)` (6.5.2.2p9). A `float` or `double` argument
or result of the environment's function has an ABI value (`ToAbi`,
`OfAbi`): such a call is `CallStep.external`'s; a call of a definition
of the units, a K&R `float` parameter included (`BindParams.consFlt`),
is `CallStep.internal`'s, or `CallStep.internalVol`'s for a definition
with a volatile parameter, or undefined (`Step.callUB`). -/
def FltCallOut (log : List Event) (u₀ : Nat) (m : Mem) (args : Array Expr) (fty : FunType) (kids : List RExpr) :
    Prop :=
  ∃ p vs fps b s blk, valsOf kids = some (.ptr p :: vs, fps) ∧ NoConflict fps ∧ m.norm p = .blk b 0 s ∧
    m.blocks b = some blk ∧ blk.alive = true ∧ (∀ v ∈ vs, Passable m v ∧ v ≠ .void) ∧
    ∃ sym h t knr, blk.kind = .function none sym ∧
      ExtCallOK L E m u₀ sym fty (args.toList.map (·.ty.ty)) vs h t knr ∧
        ExtPreOK L E log u₀ sym m (args.toList.map (·.ty.ty)) vs ∧
      ((∃ x ∈ args.toList, noAbiTy L.target x.ty.ty = true) ∨ noAbiTy L.target fty.ret.ty = true)

-- Varargs (docs/C-SEMANTICS.md, *Variadic functions*).
/-- A call to a variadic definition of the units that is outside the
domain, not undefined: one that `CallStep.internalVa` would make (from
unit `u₀`: no conflicting operands, every argument passable, compatible
types and agreeing arguments, none of them the missing value of a
function that ran off its end, 6.9.1p12, and the named parameters bound
and placed, `BindParams`, so that a placement failure stays undefined)
but that returns a structure or union (which the psABI may return
through a hidden pointer in the first register, `%rdi`, moving every
argument along: not modelled, `CallStep.internalVa` asks another result
type), or passes an argument, named or variadic, with no layout here
(`vaLayout`, `vaFixed`, `vaClass`: a `long double` or complex one, or a
C23 `nullptr_t` one, `f(1, nullptr)`, or a variadic argument of
enumerated type, which the default argument promotions the frontend
applies leave none of, C17 6.5.2.2p6, p7; a named parameter of a complete
enumerated type is placed as its compatible integer type, `vaTy`), or is made on a target whose
`va_list` is not System V's (`Target.vaList`: AAPCS64's, which
`CallStep.internalVa` does not lay out). A `float` or `double` is of
the SSE class (the vector registers' part of the register save area,
128 of its 176 bytes) and laid out; a `long double` is of the X87 and
X87UP classes on the default target
(passed in memory, psABI §3.2.3) and has `double`'s format, so the SSE
class, on `x86_64_linux_ldbl64`, but the slice's policy excludes it on
every target (`FltCallOut`, `noAbiTy`), and `vaClass` gives it none. A
variadic definition is prototyped, so its parameters receive their
declared types. A layout that fails only because a value does not encode
at its type's chunk (`Mem.encode`) is undefined (`Step.callUB`), as a
failure to bind a named parameter is: the clause names types only. -/
def VaCallOut (u₀ : Nat) (m : Mem) (args : Array Expr) (fty : FunType) (kids : List RExpr) : Prop :=
  ∃ p vs fps b s blk u sym d body, valsOf kids = some (.ptr p :: vs, fps) ∧ NoConflict fps ∧ m.norm p = .blk b 0 s ∧
    m.blocks b = some blk ∧ blk.alive = true ∧ (∀ v ∈ vs, Passable m v ∧ v ≠ .void) ∧
    blk.kind = .function (some u) sym ∧ L.funDefIn u sym = some (d, body) ∧ d.type.variadic = true ∧
    L.CompatTy u u₀ (.function d.type) (.function fty) ∧
    ArgsOK L.target (L.CompatTy u₀ u) (!fty.prototyped && body.knr) d.type.variadic (args.toList.map (·.ty.ty))
      (body.params.toList.map (·.incoming.ty.nonAtomic)) vs ∧
    (∃ a' m' bs, BindParams L (Act.start u d body) m body.params.toList (vs.take body.params.size) a' m' bs) ∧
    ((∃ c, d.type.ret.ty.nonAtomic = .composite c) ∨
      vaFixed L.target 0 vaGpEnd 0 (body.params.toList.map (vaTy (L.enums u) ·.incoming.ty.nonAtomic)) = none ∨
      (∃ t ∈ (args.toList.map (·.ty.ty)).drop body.params.size, vaClass L.target t = none ∨ chunkOf L.target #[] t = none) ∨
      L.target.vaList ≠ .sysvX86_64)
/-- Some argument type past the first `n` (the parameters of a
prototype; the rest are its variadic arguments, C11 6.5.2.2p7) is a
structure or union. Its bytes would reach the environment with no type
saying how to place them (an `AbiVal.agg` has none, and a variadic
callee's `va_arg` names the type, 7.16.1.1p2), so `CallStep.external`
passes no such argument: outside the domain. -/
def VarAggs (n : Nat) (ts : List CType) : Prop := ∃ t ∈ ts.drop n, ∃ c, t = .composite c

/-- A call from unit `u₀` to the environment's function that `CallStep.external`
leaves out for a structure or union variadic argument alone (`VarAggs`
of the type `ExtCallOK` finds): not undefined (`Step.callUB`). -/
def ExtVarAggs (u₀ : Nat) (m : Mem) (args : Array Expr) (fty : FunType) (kids : List RExpr) : Prop :=
  ∃ p vs fps b s blk sym h t knr, valsOf kids = some (.ptr p :: vs, fps) ∧ m.norm p = .blk b 0 s ∧
    m.blocks b = some blk ∧ blk.kind = .function none sym ∧
    ExtCallOK L E m u₀ sym fty (args.toList.map (·.ty.ty)) vs h t knr ∧
    VarAggs t.params.length (args.toList.map (·.ty.ty))

/-- A call from unit `u₀` with operands `kids` that could be made but for
its arguments' layouts: the callee is a live function, the operands do
not conflict, every argument is passable and not the missing value of a
call (6.9.1p12), and the call's type and
arguments fit the definition (`CallStep.internal`: compatible types,
agreeing arguments) or the environment's function (`CallStep.external`:
`ExtCallOK` and the contract's precondition). Only such a call, with a
structure or union argument whose padding layout is unknown, is left out
of `Step.callUB`; one that fails for another of these reasons is
undefined whatever its arguments' layouts. -/
def CallReady (log : List Event) (u₀ : Nat) (m : Mem) (args : Array Expr) (fty : FunType) (kids : List RExpr) :
    Prop :=
  ∃ p vs fps b s blk, valsOf kids = some (.ptr p :: vs, fps) ∧ NoConflict fps ∧ m.norm p = .blk b 0 s ∧
    m.blocks b = some blk ∧ blk.alive = true ∧ (∀ v ∈ vs, v ≠ .void ∧ Passable m v) ∧
    ((∃ sym h t knr, blk.kind = .function none sym ∧
        ExtCallOK L E m u₀ sym fty (args.toList.map (·.ty.ty)) vs h t knr ∧
        ExtPreOK L E log u₀ sym m (args.toList.map (·.ty.ty)) vs) ∨
      ∃ u sym d body, blk.kind = .function (some u) sym ∧ L.funDefIn u sym = some (d, body) ∧
        L.CompatTy u u₀ (.function d.type) (.function fty) ∧
        ArgsOK L.target (L.CompatTy u₀ u) (!fty.prototyped && body.knr) d.type.variadic (args.toList.map (·.ty.ty))
          (body.params.toList.map (·.incoming.ty.nonAtomic)) vs)

/-- A call with operands `kids` into a definition of the units with a
structure or union parameter with a volatile part (`VolAggParams`),
which no rule binds: not undefined (`Step.callUB`). -/
def IntVolAgg (m : Mem) (kids : List RExpr) : Prop :=
  ∃ p vs fps b s blk u sym d body, valsOf kids = some (.ptr p :: vs, fps) ∧ m.norm p = .blk b 0 s ∧
    m.blocks b = some blk ∧ blk.kind = .function (some u) sym ∧ L.funDefIn u sym = some (d, body) ∧
    VolAggParams (L.comps u) body

-- Atomic complex parameters (complex): parameters no rule binds.
/-- A function some parameter of which is declared with an atomic
complex type (`_Atomic double _Complex`): no rule binds it, as atomic
complex objects are outside the semantics (`chunkOf`, so `accessOf`, has
none, so `BindParams` cannot store the argument; docs/C-SEMANTICS.md,
*Complex types*), though C17 6.9.1p10 assigns the argument to it. -/
def AtomicCplxParams (body : FunctionBody) : Prop :=
  ∃ q ∈ body.params.toList, ∃ fk sz al, q.var.type.ty = .atomic (.complex fk) sz al

/-- A call with operands `kids` into a definition of the units with an
atomic complex parameter (`AtomicCplxParams`), which no rule binds: not
undefined (`Step.callUB`) when it could be made (`CallReady`), as for
`IntVolAgg`. -/
def IntAtomicCplx (m : Mem) (kids : List RExpr) : Prop :=
  ∃ p vs fps b s blk u sym d body, valsOf kids = some (.ptr p :: vs, fps) ∧ m.norm p = .blk b 0 s ∧
    m.blocks b = some blk ∧ blk.kind = .function (some u) sym ∧ L.funDefIn u sym = some (d, body) ∧
    AtomicCplxParams body

-- Enumerated types at the boundary (enum-abi): parameters no rule binds.
/-- A function some parameter of which is declared with an enumerated
type, or an atomic one (`_Atomic enum E`, its non-atomic type
`CType.nonAtomic` enumerated), that has no chunk in the enum table `es`
of the definition's unit (`chunkOf`): an atomic one, or one whose
compatible type is `_Bool` (a C23 `enum E : bool`), bit-precise, or
unknown (an incomplete enumeration). No rule binds it (`accessOf` has
none, so `BindParams` cannot store the argument). A complete enumerated
parameter whose compatible type is neither of those has that type's
chunk, a one-byte one too since docs/design/ENUMS.md E5a (a GCC `packed`
enumeration compatible with `unsigned char` or `signed char`), and
`BindParams` binds it. A call into a definition with a parameter no rule binds, by the
units that could be valid (`IntEnumCall`) or by the environment (which
`DefCovered` refuses: `Event.callInUncovered`), is outside the domain,
not undefined: a value of enumerated type can be passed (`ToAbi.enum`,
`OfAbi.enum`), and C17 6.9.1p10 assigns it to the parameter. -/
def EnumParams (T : Target) (es : Array EnumInfo) (body : FunctionBody) : Prop :=
  ∃ q ∈ body.params.toList, ∃ e, q.var.type.ty.nonAtomic = .enum e ∧ chunkOf T es q.var.type.ty = none

/-- A call from unit `u₀` with operands `kids` into a definition of the
units, of unit `u`, with a parameter of enumerated type that no rule
binds (`EnumParams`, in `u`'s enum table), that could be valid: what `CallReady` asks of a call into the
units (the callee a live function, the operands not conflicting, every
argument passable and not the missing value of a call, 6.9.1p12, the
call's type compatible with the definition's, 6.5.2.2p9, and the
arguments agreeing with the parameters in number and type, 6.5.2.2p6;
`Linked.CompatTy` counts an enumerated type compatible with its
compatible integer type, 6.7.2.2p4). Not
undefined (`Step.callUB`): outside the domain. In a call without a
prototype into an old-style definition, an argument for an atomic
parameter is not compared with it (*(choice)*): the pinned frontend
leaves such a parameter's incoming type unpromoted (`_Atomic enum E`,
not the promoted type of `E`'s compatible type, 6.5.2.2p6), so the
argument, which the default argument promotions have promoted, cannot
be compared with it. The number of arguments, and those for the other
parameters, are still checked. -/
def IntEnumCall (u₀ : Nat) (m : Mem) (args : Array Expr) (fty : FunType) (kids : List RExpr) : Prop :=
  ∃ p vs fps b s blk u sym d body, valsOf kids = some (.ptr p :: vs, fps) ∧ NoConflict fps ∧ m.norm p = .blk b 0 s ∧
    m.blocks b = some blk ∧ blk.alive = true ∧ (∀ v ∈ vs, v ≠ .void ∧ Passable m v) ∧
    blk.kind = .function (some u) sym ∧ L.funDefIn u sym = some (d, body) ∧ EnumParams L.target (L.enums u) body ∧
    L.CompatTy u u₀ (.function d.type) (.function fty) ∧
    ArgsOK L.target
      (fun a t => L.CompatTy u₀ u a t.nonAtomic ∨ ((!fty.prototyped && body.knr) = true ∧ t.isAtomic = true))
      (!fty.prototyped && body.knr) d.type.variadic (args.toList.map (·.ty.ty))
      (body.params.toList.map (·.incoming.ty)) vs

/-- The calls `Step.callUB` may make undefined when they have no step:
all but those that could be made but for a structure or union argument
of unknown padding layout (`AggsLaidOut`, `CallReady`) or for a structure
or union variadic argument to the environment (`ExtVarAggs`), or into a
definition with a structure or union parameter with a volatile part
(`IntVolAgg`) or with an atomic complex parameter (`IntAtomicCplx`),
which are outside the domain; and none that could be
valid into a definition with a parameter of enumerated type that no
rule binds (`IntEnumCall`: an atomic, `bool`-backed, bit-precise or
incomplete one, `EnumParams`), ready or not: a call through a function type whose
parameter is the enumerated type's compatible integer type is compatible
with it (C17 6.7.2.2p4, 6.7.6.3p15). One into such a definition that could
not be valid (an incompatible type, `((void (*)(double))cbc)(1.0)` for
`void cbc(enum b x)`, `enum b : bool`; the wrong number of arguments,
`((void (*)())cbkx)()` for the old-style `cbkx`; or an argument undefined
to pass) stays undefined. A call into a definition whose enumerated
parameters all have a chunk is none of these: it steps, or is undefined,
as any call. -/
def CallUBGuard (log : List Event) (u₀ : Nat) (m : Mem) (args : Array Expr) (fty : FunType) (kids : List RExpr) :
    Prop :=
  ((AggsLaidOut L.target (L.comps u₀) (L.enums u₀) (args.toList.map (·.ty.ty)) ∧ ¬ ExtVarAggs L E u₀ m args fty kids ∧
      ¬ IntVolAgg L m kids ∧ ¬ IntAtomicCplx L m kids) ∨
    ¬ CallReady L E log u₀ m args fty kids) ∧ ¬ IntEnumCall L u₀ m args fty kids

/-- A call node at an evaluable position of `e`, every operand
evaluated, and the callee resolved: a step into a function of the units,
or an external call. -/
inductive CallStep (log : List Event) : RExpr → ExprCont → Cont → Act → List Frame → Mem → Option Event → State → Prop
  /-- A call to a function defined by one of the units (C11 6.5.2.2p4–10):
  the arguments are already converted to the parameter types (or, for a
  call without a prototype, promoted); the call's function type must be
  compatible with the definition's (6.5.2.2p9, `Linked.CompatTy`), and the
  arguments must agree with the parameters as the definition receives
  them (6.5.2.2p6, `ArgsOK`); the callee's parameters are allocated and
  assigned. Passing an indeterminate value, or a pointer to an object
  whose lifetime has ended, is undefined (`Passable`, an explicit
  restriction: docs/C-SEMANTICS.md, *Restrictions*), as is passing the
  missing value of a call (6.9.1p12), a variadic argument too, which no
  parameter binds. -/
  | internal {e c k a stk m fn args fty gen ty kids e' p vs fps b s blk u sym d body a' m' bs} :
      Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e' →
      valsOf kids = some (.ptr p :: vs, fps) → NoConflict fps →
      m.norm p = .blk b 0 s → m.blocks b = some blk → blk.alive → blk.kind = .function (some u) sym →
      L.funDefIn u sym = some (d, body) → d.type.variadic = false →
      L.CompatTy u a.unit (.function d.type) (.function fty) →
      ArgsOK L.target (L.CompatTy a.unit u) (!fty.prototyped && body.knr) d.type.variadic (args.toList.map (·.ty.ty))
        (body.params.toList.map (·.incoming.ty.nonAtomic)) vs →
      (∀ v ∈ vs, Passable m v) → hasVolParam body = false →
      retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false →
      BindParams L (Act.start u d body) m body.params.toList vs a' m' bs →
      CallStep log e c k a stk m none (.stmt body.body (.endBlock bs .stop) a' (.internal e' c k a :: stk) m')
  /-- A call as `internal` to a function with volatile parameters: binding
  them initialises them, so the function first writes each of them,
  volatile writes with their events (`volEntry`, docs/C-SEMANTICS.md,
  *Volatile accesses*). -/
  | internalVol {e c k a stk m fn args fty gen ty kids e' p vs fps b s blk u sym d body a' m' bs} :
      Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e' →
      valsOf kids = some (.ptr p :: vs, fps) → NoConflict fps →
      m.norm p = .blk b 0 s → m.blocks b = some blk → blk.alive → blk.kind = .function (some u) sym →
      L.funDefIn u sym = some (d, body) → d.type.variadic = false →
      L.CompatTy u a.unit (.function d.type) (.function fty) →
      ArgsOK L.target (L.CompatTy a.unit u) (!fty.prototyped && body.knr) d.type.variadic (args.toList.map (·.ty.ty))
        (body.params.toList.map (·.incoming.ty.nonAtomic)) vs →
      (∀ v ∈ vs, Passable m v) → hasVolParam body = true →
      retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false →
      BindParams L (Act.start u d body) m body.params.toList vs a' m' bs →
      CallStep log e c k a stk m none (.stmt (volEntry body) (.endBlock bs .stop) a' (.internal e' c k a :: stk) m')
  /-- **A call as `internal` to a definition whose result is returned in
  memory** (`retInMem`, psABI §3.2.3; C17 6.2.4p8): after the arguments
  are evaluated, the call allocates the result object, a fresh block of
  the result's size and alignment, storage with no declared type
  (`.untyped`, as `CallStep.externalMem`'s temporary, so that the
  callee's return may store every byte of the result, a `const`
  member's too: `Step.retInternalMem`). Its address is the callee's
  result object (`Act.resDest`, `Act.startIn`); no construct of the
  source names it. The object belongs to the caller: the full expression
  keeps it until its evaluation ends (`ExprCont.addTmp`,
  `Step.tmpsEnd`), and it is recorded in the caller's activation
  (`Cont.addBase`, as `__builtin_alloca`'s object), so that a jump
  abandoning the full expression leaves it to the caller's return
  (until then it stays in the memory every `asm` contract sees,
  `Mem.envView`, as every other object of the units). Where the
  parameters cannot be bound, the call is undefined, as for `internal`
  (`Step.callUB`, within its guards). -/
  | internalMem {e c k a stk m fn args fty gen ty kids e' p vs fps b s blk u sym d body n al m₀ bt a' m' bs} :
      Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e' →
      valsOf kids = some (.ptr p :: vs, fps) → NoConflict fps →
      m.norm p = .blk b 0 s → m.blocks b = some blk → blk.alive → blk.kind = .function (some u) sym →
      L.funDefIn u sym = some (d, body) → d.type.variadic = false →
      L.CompatTy u a.unit (.function d.type) (.function fty) →
      ArgsOK L.target (L.CompatTy a.unit u) (!fty.prototyped && body.knr) d.type.variadic (args.toList.map (·.ty.ty))
        (body.params.toList.map (·.incoming.ty.nonAtomic)) vs →
      (∀ v ∈ vs, Passable m v) →
      hasVolParam body = false → retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = true →
      objSize L.target (L.comps u) (L.enums u) d.type.ret.ty = some n → objAlign L.target (L.comps u) (L.enums u) d.type.ret.ty = some al →
      m.alloc n al .untyped (.object true) .unit false = (m₀, bt) →
      BindParams L (Act.startIn u d body (some (.blk bt 0 .whole))) m₀ body.params.toList vs a' m' bs →
      CallStep log e c k a stk m none
        (.stmt body.body (.endBlock bs .stop) a' (.internal e' (c.addTmp bt) (k.addBase bt) a :: stk) m')
  /-- As `internalMem`, for a definition with volatile parameters, which
  it first writes (`volEntry`, as `internalVol`). -/
  | internalMemVol {e c k a stk m fn args fty gen ty kids e' p vs fps b s blk u sym d body n al m₀ bt a' m' bs} :
      Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e' →
      valsOf kids = some (.ptr p :: vs, fps) → NoConflict fps →
      m.norm p = .blk b 0 s → m.blocks b = some blk → blk.alive → blk.kind = .function (some u) sym →
      L.funDefIn u sym = some (d, body) → d.type.variadic = false →
      L.CompatTy u a.unit (.function d.type) (.function fty) →
      ArgsOK L.target (L.CompatTy a.unit u) (!fty.prototyped && body.knr) d.type.variadic (args.toList.map (·.ty.ty))
        (body.params.toList.map (·.incoming.ty.nonAtomic)) vs →
      (∀ v ∈ vs, Passable m v) →
      hasVolParam body = true → retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = true →
      objSize L.target (L.comps u) (L.enums u) d.type.ret.ty = some n → objAlign L.target (L.comps u) (L.enums u) d.type.ret.ty = some al →
      m.alloc n al .untyped (.object true) .unit false = (m₀, bt) →
      BindParams L (Act.startIn u d body (some (.blk bt 0 .whole))) m₀ body.params.toList vs a' m' bs →
      CallStep log e c k a stk m none
        (.stmt (volEntry body) (.endBlock bs .stop) a' (.internal e' (c.addTmp bt) (k.addBase bt) a :: stk) m')
  -- Varargs (docs/C-SEMANTICS.md, *Variadic functions*).
  /-- A call as `internal` to a variadic definition (C11 6.5.2.2p7, p8):
  the named parameters are bound to the first arguments; the variadic
  arguments, the rest (already promoted, 6.5.2.2p7), are the abstract
  list of the activation (`vaArgsOf`), laid out as the System V psABI
  passes them (`vaLayout`, §3.2.3, §3.5.7: past the registers and the
  stack bytes the named parameters take, `vaFixed`, an enumerated one as
  its compatible integer type, `vaTy`, the two register
  banks apart) in a register save area `R` of 176 bytes
  and an overflow area `O` (of at least one byte: an empty block's start
  would also be its end, a third candidate for an address where one object
  ends and another begins, `Mem.IntToPtr`), both aligned to 16, new automatic blocks of
  the activation that end when it returns, and the slots' units and
  types recorded (`Mem.vaInstall`). The activation records `R`, `O` and
  the initial offsets for `va_start` (`Act.va`). A variadic argument must
  be passable, as a named one (`Passable`, restriction), and the areas
  must have a placement (restriction, as for the parameters). A function
  with volatile parameters first writes them (`volEntry`, as
  `internalVol`). The layout is System V's, so the target must use it
  (`Target.vaList`; a call on another target is outside the domain,
  `VaCallOut`). -/
  | internalVa {e c k a stk m fn args fty gen ty kids e' p vs fps b s blk u sym d body a' m' bs gp fo o lay osz} :
      Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e' →
      valsOf kids = some (.ptr p :: vs, fps) → NoConflict fps →
      m.norm p = .blk b 0 s → m.blocks b = some blk → blk.alive → blk.kind = .function (some u) sym →
      L.funDefIn u sym = some (d, body) → d.type.variadic = true → (∀ c, d.type.ret.ty.nonAtomic ≠ .composite c) →
      L.CompatTy u a.unit (.function d.type) (.function fty) →
      ArgsOK L.target (L.CompatTy a.unit u) (!fty.prototyped && body.knr) d.type.variadic (args.toList.map (·.ty.ty))
        (body.params.toList.map (·.incoming.ty.nonAtomic)) vs →
      (∀ v ∈ vs, Passable m v) →
      BindParams L (Act.start u d body) m body.params.toList (vs.take body.params.size) a' m' bs →
      vaFixed L.target 0 vaGpEnd 0 (body.params.toList.map (vaTy (L.enums u) ·.incoming.ty.nonAtomic)) = some (gp, fo, o) →
      vaLayout L.target gp fo o
        (vaArgsOf a.unit ((args.toList.map (snapLens a m ·.ty.ty)).drop body.params.size)
          (vs.drop body.params.size)) =
        some (lay, osz) →
      (∃ pl, Mem.Consistent ((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc (max osz 1) 16 .untyped (.object true) .unit false).1 pl) →
      L.target.vaList = .sysvX86_64 →
      CallStep log e c k a stk m none
        (.stmt (if hasVolParam body then volEntry body else body.body)
          (.endBlock (bs ++ [(m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).2, ((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc (max osz 1) 16 .untyped (.object true) .unit false).2]) .stop)
          { a' with va := some ⟨(m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).2, ((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc (max osz 1) 16 .untyped (.object true) .unit false).2, gp,
              fo, o⟩ }
          (.internal e' c k a :: stk)
          (((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc (max osz 1) 16 .untyped (.object true) .unit false).1.vaInstall (m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).2
            ((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc (max osz 1) 16 .untyped (.object true) .unit false).2 lay))
  /-- A call to a function of the environment: the call's function type
  must be compatible with the function's type, with which every
  declaration of it in the units is compatible (6.5.2.2p9, 6.2.7p2;
  `ExtCallOK`: the type its contract gives, if any, in the home the
  first call chose, matching every earlier call, and this call is
  recorded, `Mem.recordExt`); the
  arguments become ABI values (exposing the blocks of pointers),
  everything reachable from them is shared (`ExposeClosure`, from `m₁`
  to `m₂`); the precondition of its contract, given the trace so far,
  the arguments and the shared view of `m₂`, the memory after that
  sharing and after the shared bytes' fragments are resolved
  (`Mem.RevealShared`, from `m₂` to `m₃`, the memory the call continues
  from; where none can be, `CallStep.placeRefused`), with the arguments as
  `Mem.argViewsAt` presents them (`Mem.sharedView`, without that record), holds
  (where it fails, the call is undefined, `Step.callPreUB`); and the
  environment has control. The result must not be a `long double`: it
  would have no ABI value to return (`FltCallOut`). The event's layout
  witness `sp` (the end of the call's argument window, `Event.extCall`)
  is any: the source does not know the stack, and the ABI relation fixes
  the witness to the machine's (`Abi.AbiMatch`), as it fixes other
  compiler-chosen addresses. -/
  | external {e c k a stk m fn args fty gen ty kids e' p vs fps b s blk sym h t knr m₁ abis m₂ m₃ sp} :
      Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e' →
      valsOf kids = some (.ptr p :: vs, fps) → NoConflict fps →
      m.norm p = .blk b 0 s → m.blocks b = some blk → blk.alive → blk.kind = .function none sym →
      ExtCallOK L E m a.unit sym fty (args.toList.map (·.ty.ty)) vs h t knr → noAbiTy L.target fty.ret.ty = false →
      ¬ VarAggs t.params.length (args.toList.map (·.ty.ty)) →
      (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m₃.histView log))
        (m₃.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (args.toList.map (·.ty.ty)) vs) m₃.sharedView →
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((args.toList.map (·.ty.ty)).zip vs) m₁ abis → abis.length = vs.length →
      m₁.ExposeClosure vs m₂ → m₂.RevealShared m₃ → retInMem L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = false →
      CallStep log e c k a stk m (some (.extCall sym abis sp))
        (.wait (.pending sym abis [] fty.ret e' c k a :: stk)
          (m₃.recordExt sym h ⟨a.unit, fty, args.toList.map (·.ty.ty), vs⟩).pushView)
  /-- The placement refusal of `CallStep.external` (issue #309;
  docs/C-SEMANTICS.md, *Restrictions*, 1): the call's preparation
  (`ExtPrep`: the arguments' conversion, their sharing and the
  resolution of the shared bytes' fragments) fails at `m`, but only for
  want of a placement: its placement-free shape holds (`ExtPrepShape`,
  #1132; no address `Mem.ValidAddr` allows for a live block to reveal,
  or `Mem.DeadAddr` for a dead pointee). A resource limit, not undefined
  behaviour of C17: a silent step to `State.refused`, a fault, provided
  the contract's precondition holds at some completion of the view
  (`ExtPreSome`, which includes the shape); where it fails at every one,
  the call is undefined (`Step.callPreCompUB`). Otherwise as
  `CallStep.external`. A call step, so that `Step.callUB` does not
  apply. -/
  | placeRefused {e c k a stk m fn args fty gen ty kids e' p vs fps b s blk sym h t knr} :
      Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e' →
      valsOf kids = some (.ptr p :: vs, fps) → NoConflict fps →
      m.norm p = .blk b 0 s → m.blocks b = some blk → blk.alive → blk.kind = .function none sym →
      ExtCallOK L E m a.unit sym fty (args.toList.map (·.ty.ty)) vs h t knr → noAbiTy L.target fty.ret.ty = false →
      ¬ VarAggs t.params.length (args.toList.map (·.ty.ty)) →
      ExtPreSome L E log a.unit sym m (args.toList.map (·.ty.ty)) vs →
      ¬ ExtPrep L a.unit m (args.toList.map (·.ty.ty)) vs →
      CallStep log e c k a stk m none .refused
  /-- As `external`, for a function whose result is returned in memory
  (`retInMem`, psABI §3.2.3): after the arguments are shared and the
  shared bytes resolved, a fresh temporary of the result's size and
  alignment is allocated, storage with no declared type (`.untyped`), so
  that the callee may write every byte of the result, a `const` or
  `volatile` member's too (psABI §3.2.3: the caller provides the
  storage; this rule and `Step.extRet` make no typed access to the
  temporary, whose result `ExtRetVal` reads as bytes; the environment's
  access to it is raw access to shared storage, `Mem.EnvOps`, and a
  callback given its address as the callback's own result destination
  finds no object there, so that call in fails `InArgs.mem` and is the
  environment's violation, `EnvViolation`); it
  is placed (`Mem.Reveal`) and its address passed first, as INTEGER
  bits, and its block shared, but not exposed: the buffer is no object
  of the program's (C17 gives a structure result no object unless it
  has an array member, 6.2.4p8), so no conversion of an integer to a
  pointer (`Mem.IntToPtr`, `Mem.Cand`), no decoded pointer and no pointer
  from the environment gets its provenance, while the environment
  reaches it as shared storage (`Mem.SharedAt`); the pending call's caller
  keeps it (`Act.outDest`) for `Step.extRet`, and the full expression
  keeps it until its end (`ExprCont.tmps`, `Step.tmpsEnd`, C17 6.2.4p8;
  also in the caller's base, `Cont.addBase`, for a jump that abandons the
  full expression). Where the temporary cannot
  be placed, `CallStep.placeMemRefused`. Sketch; the premises are
  normative. -/
  | externalMem {e c k a stk m fn args fty gen ty kids e' p vs fps b s blk sym h t knr m₁ abis m₂ m₃ sp n al m₃' bt m₄ a₀ blkT} :
      Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e' →
      valsOf kids = some (.ptr p :: vs, fps) → NoConflict fps →
      m.norm p = .blk b 0 s → m.blocks b = some blk → blk.alive → blk.kind = .function none sym →
      ExtCallOK L E m a.unit sym fty (args.toList.map (·.ty.ty)) vs h t knr → noAbiTy L.target fty.ret.ty = false →
      ¬ VarAggs t.params.length (args.toList.map (·.ty.ty)) →
      (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m₃.histView log))
        (m₃.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (args.toList.map (·.ty.ty)) vs) m₃.sharedView →
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((args.toList.map (·.ty.ty)).zip vs) m₁ abis → abis.length = vs.length →
      m₁.ExposeClosure vs m₂ → m₂.RevealShared m₃ → retInMem L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = true →
      objSize L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = some n → objAlign L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = some al →
      m₃.alloc n al .untyped (.object true) .unit false = (m₃', bt) →
      m₃'.Reveal bt m₄ a₀ → m₄.blocks bt = some blkT →
      CallStep log e c k a stk m (some (.extCall sym (.mk 64 (BitVec.ofNat 64 a₀) :: abis) sp))
        (.wait (.pending sym (.mk 64 (BitVec.ofNat 64 a₀) :: abis) [] fty.ret e' (c.addTmp bt) (k.addBase bt)
            { a with outDest := some (.blk bt 0 .whole) } :: stk)
          ((m₄.update bt { blkT with shared := true }).recordExt sym h ⟨a.unit, fty, args.toList.map (·.ty.ty), vs⟩).pushView)
  /-- The placement refusal of `CallStep.externalMem` (issue #309): the
  temporary for the result has no address (`Mem.Reveal`: no address
  satisfies `Mem.ValidAddr` for the fresh block: aligned, nonzero, with
  the whole block below the address bound, clear of every placed block
  whose lifetime overlaps it, and part of some placement). A resource limit, not undefined behaviour of C17: a silent step
  to `State.refused`, a fault, as `CallStep.placeRefused`. Otherwise as
  `CallStep.externalMem`, with its precondition (where that fails, the
  call is undefined, `Step.callPreUB`). A call step, so that
  `Step.callUB` does not apply. -/
  | placeMemRefused {e c k a stk m fn args fty gen ty kids e' p vs fps b s blk sym h t knr m₁ abis m₂ m₃ n al m₃' bt} :
      Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e' →
      valsOf kids = some (.ptr p :: vs, fps) → NoConflict fps →
      m.norm p = .blk b 0 s → m.blocks b = some blk → blk.alive → blk.kind = .function none sym →
      ExtCallOK L E m a.unit sym fty (args.toList.map (·.ty.ty)) vs h t knr → noAbiTy L.target fty.ret.ty = false →
      ¬ VarAggs t.params.length (args.toList.map (·.ty.ty)) →
      (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m₃.histView log))
        (m₃.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (args.toList.map (·.ty.ty)) vs) m₃.sharedView →
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((args.toList.map (·.ty.ty)).zip vs) m₁ abis → abis.length = vs.length →
      m₁.ExposeClosure vs m₂ → m₂.RevealShared m₃ → retInMem L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = true →
      objSize L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = some n → objAlign L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = some al →
      m₃.alloc n al .untyped (.object true) .unit false = (m₃', bt) →
      (¬ ∃ m₄ a₀, m₃'.Reveal bt m₄ a₀) →
      CallStep log e c k a stk m none .refused

/-- The function at address `fa` that the environment may call: a live
function block of the units revealed at `fa`, shared with the
environment (exported, or its address escaped), with a non-variadic
definition. The environment calls an address, not a name: two units'
`static int f(void)` whose addresses both escape are two functions, told
apart by their addresses (a shared block is revealed, and live blocks are
disjoint in every consistent placement, so at most one is at `fa`). A K&R definition may be
called too: its arguments are read with the types it receives
(`Param.incoming`, the promoted ones; C11 6.5.2.2p6), which is how a
caller with a matching prototype, `int f(void);` for `int f() { ... }`,
passes them. -/
def CallInTarget (m : Mem) (fa : Nat) (u : Nat) (d : FunctionDecl) (body : FunctionBody) : Prop :=
  ∃ b blk f, m.blocks b = some blk ∧ blk.alive ∧ blk.shared ∧ blk.addr = some fa ∧
    blk.kind = .function (some u) f ∧ L.funDefIn u f = some (d, body) ∧ d.type.variadic = false

/-- **The shape rule for a call in** (decision 50, docs/design/ABI-MATCH.md,
section 4): the arguments `args` of a call by the environment at address
`fa` have the shapes the ABI relation reads from them. At an address
where no function may be called (`CallInTarget` fails: the middle of a
function, or a definition the environment cannot call, such as a static
function it never saw), no signature gives the shapes, so any arguments
fit: the call in is a violation whatever arguments it carries, if its
operations are admissible (`EnvViolation`). At a
covered definition (`DefCovered`), there is one value per entry of its
incoming list (`inShapes`), which an argument the environment did not
pass (`AbiVal.unread`) has too. A call in to a definition the
environment may call (`CallInTarget`) that is not covered is no
`callIn`: its event is `callInUncovered`. -/
def CallInShape (m : Mem) (fa : Nat) (args : List AbiVal) : Prop :=
  (¬ ∃ u d body, CallInTarget L m fa u d body) ∨
  ∃ u d body, CallInTarget L m fa u d body ∧ DefCovered L.target (L.comps u) (L.enums u) d.type body = true ∧
    inShapes L u d body = args.map (fun a => some a.shape)

/-- **The shape rule for a return** (decision 50, docs/design/ABI-MATCH.md,
section 4): the result `r` the environment returns from the
pending call at the head of the stack `stk` has the shape of the call's result
type: none for `void`, otherwise a value of the type's shape
(`tyShape`, with the calling unit's tables). A result is never
`unread`: the results the ABI relation covers come in registers, which
are always readable, and for the others (an aggregate result, which SysV
may return through memory the caller provides) `unread` is excluded
because it is reserved for a call in's arguments. Any other
result passes the shape check when no call is at the head (nothing
pending, or an `asm` block); whether it is then a violation is
`EnvViolation`'s. -/
def RetShape : List Frame → Option AbiVal → Prop
  | _, some (.unread ..) => False
  | .pending _ _ _ rt _ _ _ a :: _, r =>
    match rt.ty.nonAtomic, r with
    | .void, none => True
    | t, some v =>
      (if retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty then some (.int 64)
        else tyShape L.target (L.comps a.unit) (L.enums a.unit) t) = some v.shape
    | _, _ => False
  | _, _ => True

/-- The environment broke its contract with event `ev`: its operations
are not permitted (`Mem.EnvBadOps`), or they are (`Mem.EnvOps`) and the
response is not (no pending external call at the head of the stack to
return from, an `asm` block or nothing being there, the contract forbids
it, an ill-formed value, no such function to call, or it leaves a live
announcement where the units' frames go: a call in's in `[lo, top)`
(`Mem.EnvMeets`), a call out's return's in `[lo, sp)`, from the
innermost call in progress's `lo` to its pending call out's witness
`sp`, when the trace has such a call (`RetBreach`, `activeCalls`; none
for a closed program's `main`, which starts with no `callIn`; #645 PR
C2). The
operations are judged over the area after the trace (`EnvSpec.area`:
the image's, and the stack the calls in progress hold). A call in's target
and shapes are judged in the memory after its operations, whose reads
may share the callee (issue #487); in the `callIn` event's
`Mem.EnvBadOps` arm, in the memory before them (for `callInUncovered`,
see below). No such function
includes a call in, with any arguments, at an address where no function
may be called (`CallInTarget` fails): the middle of a function, or a
function the environment cannot call (a static one it never saw). That
call in is the environment's violation by design (the coordinator's
ruling on decision 50's PR C2, docs/design/ABI-MATCH.md, *Open for PR
C*). Since every argument shape fits there (`CallInShape`), every such
call in whose operations are admissible (`Mem.EnvBadOps` or
`Mem.EnvOps`) is the violation; a machine call there is matched by
`callIn fa [] ops stackLo (Abi.inWitness d)`, for one (issue #518). A read that disagrees with
memory before any violation makes it impossible instead, as below. A call in to a
definition outside the ABI relation's domain (not `DefCovered`) that
`CallInTarget` accepts has its own event, `callInUncovered`, which is a
violation when the definition is such a target after a prefix of the
operations the environment may do (`Mem.EnvOps`), where the rest are not
permitted (`Mem.EnvBadOps`), or after all of them: a read in the response
may share the callee before a later operation breaks the contract. A
prefix with no operations judges it in the memory before them. When an
operation that is not permitted comes before the read that makes the
callee callable, no prefix has the target and this event has no step;
the machine's call in is then matched by a `callIn` event, whose
`Mem.EnvBadOps` arm judges the target in the memory before the
operations. A read that disagrees with memory before any violation makes
either event impossible. The
split matters: when the callee first becomes callable through a read in
the response, only a prefix that includes that read has the target. Under `MInv`, and with no block at the address
owned by `.envHeap`, a target after one prefix is one after every longer
permitted prefix of the same execution (`Proof.CStep.callInTarget_envOps`),
so a witness at one split carries forward to the split at the first
operation that is not permitted. A response
whose values do not have the shapes of the pending call's result
(`RetShape`) or the callee's incoming list (`CallInShape`, `inShapes`:
its parameters, after a result returned in memory's address) is impossible: it
is no violation, so the source cannot pick a response that says nothing
about the machine's values. A value of the right shape that is no value
of the type is a violation: a `_Bool` of 2, or an argument the
environment did not pass (`AbiVal.unread`, which `OfAbi` reads as no
value), or arguments with no `InArgs` (for a result returned in
memory, see `InArgs.mem`). A response whose
operations are neither, because a read disagrees with memory before any
violation, is impossible: it is no violation either, whatever else is
wrong with it, so that a disagreement about memory is never hidden in an
`envBad` trace (docs/C-SEMANTICS.md, *The environment*). An `envStep`
needs a pending external call at the head of the stack, which stays
pending; with an `asm` block or nothing at the head it is no response
to a call, classified as above. -/
def EnvViolation (log : List Event) (stk : List Frame) (m : Mem) : Event → Prop
  | .extRet r ops => RetShape L stk r ∧ (m.EnvBadOps (E.area log) ops ∨ ∃ m₁, m.EnvOps (E.area log) ops m₁ ∧
      ((∀ f args hist rt e c k a stk', stk ≠ .pending f args hist rt e c k a :: stk') ∨
        ¬ ContractOK L E log m stk (.extRet r ops) ∨
        (∃ f args hist rt e c k a stk', stk = .pending f args hist rt e c k a :: stk' ∧
          ¬ ∃ m₂ v, ExtRetVal L m₁ a rt r m₂ v) ∨
        RetBreach log m₁))
  | .callIn f args ops lo top => (CallInShape L m f args ∧ m.EnvBadOps (E.area log) ops) ∨
      ∃ m₁, m.EnvOps (E.area log) ops m₁ ∧ CallInShape L m₁ f args ∧
        (¬ ContractOK L E log m₁ stk (.callIn f args ops lo top) ∨ (¬ ∃ u d body, CallInTarget L m₁ f u d body) ∨
          (∃ u d body, CallInTarget L m₁ f u d body ∧
            ¬ ∃ m₂ vs dest, InArgs L m₁ u d body args m₂ vs dest) ∨
          m₁.EnvMeets lo top)
  | .callInUncovered f ops =>
    (∃ ops₁ ops₂ m₁, ops = ops₁ ++ ops₂ ∧ m.EnvOps (E.area log) ops₁ m₁ ∧
      (∃ u d body, CallInTarget L m₁ f u d body ∧ DefCovered L.target (L.comps u) (L.enums u) d.type body = false) ∧
      m₁.EnvBadOps (E.area log) ops₂) ∨
    ∃ m₁, m.EnvOps (E.area log) ops m₁ ∧
      ∃ u d body, CallInTarget L m₁ f u d body ∧ DefCovered L.target (L.comps u) (L.enums u) d.type body = false
  | ev@(.exit _ ops) | ev@(.abort ops) => m.EnvBadOps (E.area log) ops ∨ ∃ m₁, m.EnvOps (E.area log) ops m₁ ∧ ¬ ContractOK L E log m stk ev
  | .envStep ops => m.EnvBadOps (E.area log) ops ∨ ∃ m₁, m.EnvOps (E.area log) ops m₁ ∧
      ((∀ f args hist rt e c k a stk', stk ≠ .pending f args hist rt e c k a :: stk') ∨
        ¬ ContractOK L E log m stk (.envStep ops))
  | _ => False

/-- **A premise of `Step.envPlaceUB`** (issue #309). A call in's target
and arguments are judged in `m`, the memory before the response's
operations: the rule applies when those operations fail at placement
(`Mem.EnvPlaceFail`) and have no result (no `Mem.EnvOps`), so there is no
memory after them (issue #487). So a call in needs `InArgsDecode`, not
`InArgs`. -/
def EnvRespOK (stk : List Frame) (m : Mem) : Event → Prop
  | .extRet r _ => RetShape L stk r ∧ ∃ f args hist rt e c k a stk',
      stk = .pending f args hist rt e c k a :: stk' ∧
      ∃ m₂ v, ExtRetVal L m a rt r m₂ v
  | .envStep _ => ∃ f args hist rt e c k a stk', stk = .pending f args hist rt e c k a :: stk'
  | .callIn f args _ _ _ => ∃ u d body, CallInTarget L m f u d body ∧
      DefCovered L.target (L.comps u) (L.enums u) d.type body = true ∧
      inShapes L u d body = args.map (fun a => some a.shape) ∧ InArgsDecode L m u d body args
  | _ => True

/-- The environment broke the contract of the innermost pending `asm`
block with `ev` (docs/C-SEMANTICS.md, *Inline assembly*): an `asmRet` or
`asmStep` when no block is pending; operations outside the block's
memory permissions (`Mem.AsmBadOps`); or permitted operations
(`Mem.AsmOps`) in a response its contract forbids, or an end that
continues at a label (no block has labels: `asm goto` is rejected by the
frontend), or whose output values are not values of the outputs' types
(`OfAbiList`: the wrong number or width, a `_Bool` other than 0 or 1).
An end whose outputs include an `unread` value is impossible, not a
violation: outputs come in registers or our memory, which are always
readable (decision 50, docs/design/ABI-MATCH.md, section 4).
A callback, `exit` or `abort` during a block is checked as an
environment response (`EnvViolation`), with the block's contract and
permissions (`ContractOK`, `asmRespOK`).
As for `EnvViolation`, a response whose operations are neither
permitted nor a violation (a read that disagrees with memory) is
impossible; with no block pending, the operations are checked as the
environment's (`Mem.EnvOps`, `Mem.EnvBadOps`) before the response is
blamed on the missing block. -/
def AsmViolation (log : List Event) (stk : List Frame) (m : Mem) : Event → Prop
  | .asmRet outs ops l => (∀ v ∈ outs, v.isUnread = false) ∧ match stk with
    | .asm info ins hist rs ds _ a :: _ => m.AsmBadOps (E.area log) (asmMemory info) rs ops ∨
        ∃ m₁, m.AsmOps (E.area log) (asmMemory info) rs ops m₁ ∧
          (¬ (E.asm info).allowed (Event.eraseLog (m.histView log)) ins (Event.eraseLog hist) (.asmRet outs ops l) ∨ l ≠ none ∨
            ¬ ∃ m₂ vs, OfAbiList L.target (L.comps a.unit) (L.enums a.unit) m₁ (ds.map (·.2.ty)) outs m₂ vs)
    | _ => m.EnvBadOps (E.area log) ops ∨ ∃ m₁, m.EnvOps (E.area log) ops m₁
  | .asmStep ops => match stk with
    | .asm info ins hist rs _ _ _ :: _ => m.AsmBadOps (E.area log) (asmMemory info) rs ops ∨
        ∃ m₁, m.AsmOps (E.area log) (asmMemory info) rs ops m₁ ∧ ¬ (E.asm info).allowed (Event.eraseLog (m.histView log)) ins (Event.eraseLog hist) (.asmStep ops)
    | _ => m.EnvBadOps (E.area log) ops ∨ ∃ m₁, m.EnvOps (E.area log) ops m₁
  | _ => False

/-- A volatile access (C11 5.1.2.3p6: an access to a volatile object is
observable; 6.7.3p7: what constitutes one is implementation-defined,
docs/PROFILE.md, *Volatile*): one access of the object's full width per
lvalue conversion and per simple assignment, each an event (`Event.vol`)
with the address accessed, revealed (`Mem.Reveal`: the address is in the
trace; the object is not exposed by it), and the value as an ABI value.

* `load`: the lvalue conversion of a volatile lvalue loads as `Red.load`
  does (`Mem.LoadV`: the value stored, with its provenance; the bytes do
  not change, but for a pick, a character read's, `Mem.LoadChar`, or a wide read's, `Mem.LoadV.wide`; dead, out of bounds, misaligned or empty provenance is
  undefined, `Step.volUB`; so is an unsettled side effect on the object
  in the designator's evaluation, `WriteClash`, C17 6.5p2), and the event
  has the value as an ABI value
  (`VolAbi`: a pointer becomes its address, revealed, not exposed). Changes
  by factors unknown to the implementation (6.7.3p7: memory-mapped
  devices, other threads, signal handlers) are outside the model: a read
  decodes the object's current modelled bytes, whatever wrote them
  (`Mem.LoadV`; a pick of an indeterminate byte writes it back,
  `Mem.LoadChar.pick`, `Mem.LoadV.wide`) (docs/PROFILE.md, *Volatile*;
  docs/TRUST.md). A load that still
  produces an indeterminate value, or a pointer to a dead object, has no
  ABI value and is undefined (an explicit restriction, as for
  arguments).
* `store`: a simple assignment to a volatile lvalue stores as
  `Red.assign` does (with its conflict checks), then the stored value is
  the event's as an ABI value (`VolAbi`: a pointer becomes its address,
  revealed, not exposed). Storing an indeterminate
  value, or a pointer to a dead object, has no ABI value and is
  undefined (an explicit restriction, as for arguments,
  docs/C-SEMANTICS.md, *Restrictions*).

Compound assignment and `++`/`--` of a volatile lvalue make two events,
a read and a write (`VolRMW`, `Step.volRMW`). -/
inductive VolStep (a : Act) : RExpr → Mem → Event → RExpr → Mem → Prop
  | load {e cst fe ty p fp m c al b off m₁ v base m₂ m₃ av rp} : e.ty.quals.volatile = true →
      accessOf L.target (L.enums a.unit) e.ty = some (c, al) → m.LoadV c al p b off m₁ v →
      ¬ WriteClash fp ⟨false, b, off, c.size, false, false, MemberRepr m b off e, touchKindAt m b off c e⟩ → m₁.Reveal b m₂ base →
      VolAbi L.target (L.enums a.unit) m₂ e.ty.ty v m₃ av →
      VolStep a (.op (.conv .lvalue e cst fe rp) ty [.loc p fp]) m (.vol false (base + off) av)
        (.val v (fp ++ [⟨false, b, off, c.size, false, false, MemberRepr m b off e, touchKindAt m b off c e⟩])) m₃
  | store {l r ty p v f₁ f₂ m c al b off m₁ base m₂ m₃ av} : l.ty.quals.volatile = true →
      accessOf L.target (L.enums a.unit) l.ty = some (c, al) → NoConflict [f₁, f₂] → m.Store c al p v b off m₁ →
      ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩ → m₁.Reveal b m₂ base →
      VolAbi L.target (L.enums a.unit) m₂ l.ty.ty v m₃ av →
      VolStep a (.op (.assign l r) ty [.loc p f₁, .val v f₂]) m (.vol true (base + off) av)
        (.val v (f₁ ++ f₂ ++ [⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩])) m₃

/-- The volatile event of an atomic access that hits a volatile bit
(`AtomicAcc.VolHit`), from the operation and the access `AtomicStep`
made (its label, and the memory after it): the object's address,
revealed, and the values the access read and wrote as ABI values
(`VolAbi`). A load is a volatile read and a store a volatile write, as
for `VolStep`; an exchange, a read-modify-write and a successful
compare-exchange make one `Event.volRMW` (the old value and the new), as
the access is one atomic read-modify-write (7.17.7.3, 7.17.7.5p2,
6.5.16.2p3); a failed compare-exchange one `Event.volRMW` with the value
read as both, the profile's reading of C17 6.7.3p8 (N1570's p7) (what
constitutes an access to a volatile object is implementation-defined),
as a locked `cmpxchg` writes its destination back when the comparison
fails (docs/TARGET-SEMANTICS.md, *Volatile accesses*). A
compare-exchange's `*expected` read (and write) is ordinary. A load,
store or exchange is through a non-volatile lvalue (one through a
volatile lvalue is `AtomicVolStep.load`, `store` or `exchange`). An
outcome whose values have no ABI value (an indeterminate value, a
pointer to a dead object) has no event: `Step.atomicHitUB`. Nor has one
whose object cannot be given an address (`Mem.Reveal` finds none): that
is restriction 1 (b), as for `Step.volUB` (docs/C-SEMANTICS.md,
*Restrictions of the supported domain*, 1). -/
inductive HitEv (a : Act) : RExpr → AtomicAcc → Mem → Event → Mem → Prop
  | load {obj o ty kids o' b off sz v m₁ base m₂ m₃ av} : obj.ty.quals.volatile = false →
      m₁.Reveal b m₂ base → VolAbi L.target (L.enums a.unit) m₂ obj.ty.ty.nonAtomic v m₃ av →
      HitEv a (.op (.atomicLoad obj o false) ty kids) (.access o' b off sz (some v) none) m₁ (.vol false (base + off) av) m₃
  | store {obj val o ty kids o' b off sz v m₁ base m₂ m₃ av} : obj.ty.quals.volatile = false →
      m₁.Reveal b m₂ base → VolAbi L.target (L.enums a.unit) m₂ obj.ty.ty.nonAtomic v m₃ av →
      HitEv a (.op (.atomicStore obj val o false) ty kids) (.access o' b off sz none (some v)) m₁ (.vol true (base + off) av) m₃
  | exchange {obj val o ty kids o' b off sz x v m₁ base m₂ m₃ av₁ m₄ av₂} : obj.ty.quals.volatile = false →
      m₁.Reveal b m₂ base → VolAbi L.target (L.enums a.unit) m₂ obj.ty.ty.nonAtomic x m₃ av₁ →
      VolAbi L.target (L.enums a.unit) m₃ obj.ty.ty.nonAtomic v m₄ av₂ →
      HitEv a (.op (.atomicExchange obj val o false) ty kids) (.access o' b off sz (some x) (some v)) m₁
        (.volRMW (base + off) av₁ av₂) m₄
  | rmw {op obj val old o ty kids o' b off sz x z m₁ base m₂ m₃ av₁ m₄ av₂} :
      m₁.Reveal b m₂ base → VolAbi L.target (L.enums a.unit) m₂ obj.ty.ty.nonAtomic x m₃ av₁ →
      VolAbi L.target (L.enums a.unit) m₃ obj.ty.ty.nonAtomic z m₄ av₂ →
      HitEv a (.op (.atomicRMW op obj val old o) ty kids) (.access o' b off sz (some x) (some z)) m₁
        (.volRMW (base + off) av₁ av₂) m₄
  | casOk {obj ex des weak so fo wb ty kids o' b off sz x v be oe e m₁ base m₂ m₃ av₁ m₄ av₂} :
      m₁.Reveal b m₂ base → VolAbi L.target (L.enums a.unit) m₂ obj.ty.ty.nonAtomic x m₃ av₁ →
      VolAbi L.target (L.enums a.unit) m₃ obj.ty.ty.nonAtomic v m₄ av₂ →
      HitEv a (.op (.atomicCompareExchange obj ex des weak so fo false wb) ty kids) (.casOk o' b off sz x v be oe e) m₁
        (.volRMW (base + off) av₁ av₂) m₄
  | casFail {obj ex des weak so fo wb ty kids o' b off sz x be oe e m₁ base m₂ m₃ av} :
      m₁.Reveal b m₂ base → VolAbi L.target (L.enums a.unit) m₂ obj.ty.ty.nonAtomic x m₃ av →
      HitEv a (.op (.atomicCompareExchange obj ex des weak so fo false wb) ty kids) (.casFail o' b off sz x be oe e) m₁
        (.volRMW (base + off) av av) m₃

/-- Atomics: an atomic access that is also a volatile one (docs/C-SEMANTICS.md,
*Atomics*): a load, store or exchange through a volatile lvalue, or an
atomic operation through a non-volatile lvalue whose access hits bytes
of an object defined `volatile` (`AtomicAcc.VolHit`, the `hit` rules). The atomic
access (`AtomicStep`) is made, and one step makes both, with one event:
for a load or a store through a volatile lvalue that of `VolStep` (the
object's address, revealed, and the value read or written as an ABI
value), for an exchange through one `Event.volRMW` (the address, the old
value and the new), for a hit `HitEv`'s. An indeterminate value, or a
pointer to a dead object, has no ABI value: the access is undefined, as
for `VolStep` (`Step.atomicVolUB`, `Step.atomicHitUB`). -/
inductive AtomicVolStep (a : Act) : RExpr → Mem → Event → RExpr → Mem → Prop
  | load {obj o ty kids m o' b off sz v r' m₁ base m₂ m₃ av} : obj.ty.quals.volatile = true →
      AtomicStep ⟨L, a⟩ (.op (.atomicLoad obj o false) ty kids) m (.access o' b off sz (some v) none) r' m₁ →
      m₁.Reveal b m₂ base → VolAbi L.target (L.enums a.unit) m₂ obj.ty.ty.nonAtomic v m₃ av →
      AtomicVolStep a (.op (.atomicLoad obj o false) ty kids) m (.vol false (base + off) av) r' m₃
  | store {obj val o ty kids m o' b off sz v r' m₁ base m₂ m₃ av} : obj.ty.quals.volatile = true →
      AtomicStep ⟨L, a⟩ (.op (.atomicStore obj val o false) ty kids) m (.access o' b off sz none (some v)) r' m₁ →
      m₁.Reveal b m₂ base → VolAbi L.target (L.enums a.unit) m₂ obj.ty.ty.nonAtomic v m₃ av →
      AtomicVolStep a (.op (.atomicStore obj val o false) ty kids) m (.vol true (base + off) av) r' m₃
  /-- An atomic exchange of a volatile object (`__atomic_test_and_set`
  through a `volatile unsigned char`, lean-c-frontend#177): one
  indivisible read-modify-write, so one event with the value read and the
  value written (`Event.volRMW`, C17 7.17.7.3). -/
  | exchange {obj val o ty kids m o' b off sz x v r' m₁ base m₂ m₃ av₁ m₄ av₂} : obj.ty.quals.volatile = true →
      AtomicStep ⟨L, a⟩ (.op (.atomicExchange obj val o false) ty kids) m (.access o' b off sz (some x) (some v)) r' m₁ →
      m₁.Reveal b m₂ base → VolAbi L.target (L.enums a.unit) m₂ obj.ty.ty.nonAtomic x m₃ av₁ →
      VolAbi L.target (L.enums a.unit) m₃ obj.ty.ty.nonAtomic v m₄ av₂ →
      AtomicVolStep a (.op (.atomicExchange obj val o false) ty kids) m (.volRMW (base + off) av₁ av₂) r' m₄
  /-- An atomic load through a non-volatile lvalue whose access, as
  `AtomicStep` makes it, hits a volatile bit (`AtomicAcc.VolHit`): a
  volatile access, more defined than C17 (6.7.3p7 (N1570's p6);
  docs/C-SEMANTICS.md, *Atomics*, *Hits*), with `HitEv`'s event. -/
  | hitLoad {obj o ty kids m acc r' m₁ ev m₃} : AtomicStep ⟨L, a⟩ (.op (.atomicLoad obj o false) ty kids) m acc r' m₁ →
      acc.VolHit m → HitEv L a (.op (.atomicLoad obj o false) ty kids) acc m₁ ev m₃ →
      AtomicVolStep a (.op (.atomicLoad obj o false) ty kids) m ev r' m₃
  /-- The same for a store. -/
  | hitStore {obj val o ty kids m acc r' m₁ ev m₃} : AtomicStep ⟨L, a⟩ (.op (.atomicStore obj val o false) ty kids) m acc r' m₁ →
      acc.VolHit m → HitEv L a (.op (.atomicStore obj val o false) ty kids) acc m₁ ev m₃ →
      AtomicVolStep a (.op (.atomicStore obj val o false) ty kids) m ev r' m₃
  /-- The same for an exchange. -/
  | hitExchange {obj val o ty kids m acc r' m₁ ev m₃} :
      AtomicStep ⟨L, a⟩ (.op (.atomicExchange obj val o false) ty kids) m acc r' m₁ →
      acc.VolHit m → HitEv L a (.op (.atomicExchange obj val o false) ty kids) acc m₁ ev m₃ →
      AtomicVolStep a (.op (.atomicExchange obj val o false) ty kids) m ev r' m₃
  /-- The same for a read-modify-write. -/
  | hitRMW {op obj val old o ty kids m acc r' m₁ ev m₃} :
      AtomicStep ⟨L, a⟩ (.op (.atomicRMW op obj val old o) ty kids) m acc r' m₁ →
      acc.VolHit m → HitEv L a (.op (.atomicRMW op obj val old o) ty kids) acc m₁ ev m₃ →
      AtomicVolStep a (.op (.atomicRMW op obj val old o) ty kids) m ev r' m₃
  /-- The same for a compare-exchange, succeeding or failing (its object
  access: `*expected`'s is ordinary). -/
  | hitCas {obj ex des weak so fo wb ty kids m acc r' m₁ ev m₃} :
      AtomicStep ⟨L, a⟩ (.op (.atomicCompareExchange obj ex des weak so fo false wb) ty kids) m acc r' m₁ →
      acc.VolHit m → HitEv L a (.op (.atomicCompareExchange obj ex des weak so fo false wb) ty kids) acc m₁ ev m₃ →
      AtomicVolStep a (.op (.atomicCompareExchange obj ex des weak so fo false wb) ty kids) m ev r' m₃

variable (log : List Event)

/-- Accesses `fp` conflict with those of an operand of an `asm`
statement evaluated before (C11 6.5p2, as `Step.asmConflictUB` applies
it), when the expression is one of its operands (docs/C-SEMANTICS.md,
*Inline assembly*). -/
def ExprCont.asmConflict : ExprCont → Footprint → Prop
  | .asmOp _ _ _ res _, fp => ∃ (j : Nat) (r' : RExpr), res[j]? = some (some r') ∧ Conflict fp r'.touched
  | .tmps _ c, fp => c.asmConflict fp
  | _, _ => False

/-- The step relation, after the trace `log` of the execution so far
(which the contracts see projected, each past snapshot restricted to
its return's mask, `Mem.histView`, and with its layout witnesses erased,
`Event.eraseLog`: `Contract.pre` and `allowed`, the `asm` contracts'
`AsmContract.pre`, `allowed` and `trap`, and `EnvSpec.topLevel`;
`openLTS` keeps it). -/
inductive Step : State → Option Event → State → Prop
  -- Statements.
  | nullSeq {s rest k a stk m} : Step (.stmt .null (.seq (s :: rest) k) a stk m) none (.stmt s (.seq rest k) a stk m)
  | nullSeqEnd {k a stk m} : Step (.stmt .null (.seq [] k) a stk m) none (.stmt .null k a stk m)
  | nullEnd {bs k a stk m} : Step (.stmt .null (.endBlock bs k) a stk m) none (.stmt .null k a stk (m.freeAll bs))
  | nullWhile {c body k a stk m} : Step (.stmt .null (.loopWhile c body k) a stk m) none
      (.stmt (.while c body) k a stk m)
  | nullDo {body c k a stk m} : Step (.stmt .null (.loopDo body c k) a stk m) none
      (.expr (.src c) (.doCond body c) k a stk m)
  | nullForStep {cond e body i k a stk m} : Step (.stmt .null (.loopFor cond (some e) body i k) a stk m) none
      (.expr (.src e) (.forStep cond (some e) body i) k a stk m)
  | nullFor {cond body i k a stk m} : Step (.stmt .null (.loopFor cond none body i k) a stk m) none
      (.stmt (.for cond none body i) k a stk m)
  /-- Reaching the `}` that ends a function returns (C11 6.9.1p12) no
  value (`.void`), also from a non-`void` function: the call is defined,
  and only a use of its value by the caller is undefined, as any use of
  `.void` other than discarding it is (no rule converts, stores, tests,
  passes or returns it). (`main` is given an explicit `return 0` by the
  frontend, 5.1.2.2.3.) -/
  | nullStop {a stk m} : Step (.stmt .null .stop a stk m) none (.ret .void .stop a stk m)
  | exprS {e k a stk m} : Step (.stmt (.expr e) k a stk m) none (.expr (.src e) .discard k a stk m)
  /-- Entering a block allocates its automatic objects (C11 6.2.4p6). -/
  | block {xs body k a stk m a' m' bs} : AllocLocals L a m xs.toList a' m' bs →
      Step (.stmt (.block xs body) k a stk m) none (.stmt .null (.seq body.toList (.endBlock bs k)) a' stk m')
  /-- A block whose objects cannot be placed (explicit restriction). -/
  | blockUB {xs body k a stk m} :
      (∀ x ∈ xs.toList, ∃ lv, a.localVar x = some lv ∧ (objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty).isSome) →
      (¬ ∃ a' m' bs, AllocLocals L a m xs.toList a' m' bs) → Step (.stmt (.block xs body) k a stk m) none .wrong
  /-- The initialisation of an automatic object at its declaration (C11
  6.8p3, 6.7.9): its steps, which initialise disjoint subobjects, taken
  in the order of the frontend's list, the first step first (`initStore`,
  `initZero`). The initialisation occurs in initialiser list order
  (6.7.9p19), and the frontend's steps are in that order, designators
  out of layout order included (since lean-c-frontend 63fa194; a GNU
  range's elements and an implicit zero step at their places in layout
  order: docs/C-SEMANTICS.md, *The order of an initialiser's writes*). The
  evaluations of the initialisers, which 6.7.9p23 leaves indeterminately
  sequenced, are made in any order: each just before its store (list
  order, `initStore`), or earlier, its value then held until its store's
  turn (`initEarly` to `initSlotsNil`; a value with the implicit conversion as if by assignment, `convAtWrite`, only as the head step, and none
  while a GNU range temporary's assignment is pending).

  A declaration without an initialiser is an `init` with no steps
  (lean-c-frontend `docs/AST.md`, `Stmt.init`), which C17 6.7.9p10 makes
  indeterminate each time it is reached: `initIndet` resets its bytes.
  This rule may also leave the object as it is, which is one of the
  values an indeterminate object may hold (`initIndet`). Within the
  compiler's slice the two agree: the object is already indeterminate
  whenever the declaration is reached, since entering its block allocates
  it so (`AllocLocals`), no statement before the declaration names it (its
  scope begins there), and the intake refuses a jump back to before such
  a declaration in its block (`Slice.gotoProblems`, `[slice.goto-back]`).
  A structure or union without an initialiser does not take this rule:
  `initAgg` zeroes it or `initIndet` makes it indeterminate (for an
  object that meets the slice's other checks, the intake's declaration
  check refuses it only when it holds a union or is `register`-like,
  `Slice.checkCompInit`). A structure or union initialised by a single
  expression (`struct s l = e;`, `wholeInit`) is not zeroed first either:
  `e` may read the object's value, which a jump back to before the
  declaration within its block leaves it with (6.2.4p6), and its store
  then writes every byte (`Step.initAggV`). -/
  | initS {x steps k a stk m b lv} : a.locals x = some b → a.localVar x = some lv →
      (holdsComp lv.type.ty = false ∨ wholeInit steps = true) →
      Step (.stmt (.init x steps) k a stk m) none (.stmt .null (.initRest b lv.type steps.toList k) a stk m)
  /-- The initialisation of a structure or union, or an array of them,
  first sets every byte of the object to zero, then takes its steps as
  `initS` does. The steps initialise the members (6.7.9p21: those not
  explicitly initialised implicitly, as zero steps); the other bytes,
  padding (6.2.6.1p6) and, for a union, those of other members than the
  initialised one (6.2.6.1p7), take unspecified values, and zero is the
  value this semantics chooses, so that reading them through another
  member of a union is no use of an indeterminate value (and so not
  undefined, `Step.condUB`), as C17 has it. -/
  | initAgg {x steps k a stk m b lv n blk} : a.locals x = some b → a.localVar x = some lv →
      holdsComp lv.type.ty = true → wholeInit steps = false → objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some n →
      m.blocks b = some blk → blk.alive → n ≤ blk.size →
      Step (.stmt (.init x steps) k a stk m) none
        (.stmt .null (.initRest b lv.type steps.toList k) a stk
          (m.update b (Mem.setBytes blk 0 (List.replicate n (.int 0)))))
  | initNil {b ty k a stk m} : Step (.stmt .null (.initRest b ty [] k) a stk m) none (.stmt .null k a stk m)
  /-- The first remaining step, a store: evaluate its initialiser, then
  store the value into its subobject (6.7.9p19: the initialisation occurs
  in initialiser list order; a later store's value may have been
  evaluated before, `initEarly`, but not its store). So the writes of
  volatile subobjects, which are observable, are made in list order, and
  the steps that name one temporary of a GNU range designator
  (`isRangeTempVar`) are taken in order too: the first assigns the
  temporary and the later ones read it (lean-c-frontend `docs/AST.md`,
  *Initialisers*), and no value is evaluated early while the first is
  pending (`initEarly`), so none reads it before it is set (GCC evaluates the range's value once, before any of its
  stores; docs/C-SEMANTICS.md, *Small constructs*). The value is
  stored at the subobject's type with the qualifier of an enclosing
  volatile object (`inheritVol`: the member `n` of `volatile struct S
  x`, declared `int`, is stored by a volatile write, `initVol`). This
  step only enters the frame of that type. The write is then made by the
  rule for the type and value. A structure or union subobject inside a
  volatile object (`.inner` of `volatile struct Outer o`) is so made
  volatile. Its value is evaluated, and then a structure value has no
  write there: its whole store would be volatile accesses, which the
  rules for structure values leave out (`VolIn`, `Step.initAggV`). Only
  the missing value of a call is undefined there (`Step.initAggUB`, C17
  6.9.1p12). -/
  | initStore {b ty path e rest k a stk m off sty} :
      subobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = some (off, sty) →
      Step (.stmt .null (.initRest b ty (.store path e :: rest) k) a stk m) none
        (.expr (.src e) (.init b off (inheritVol (L.comps a.unit) ty path.toList sty)) (.initRest b ty rest k) a stk m)
  /-- Zero initialisation of a subobject (C11 6.7.9p10): every byte
  zero, which is arithmetic zero and, on this target, the null pointer
  (psABI: the null pointer is all zero bits). The subobject's own type
  has no volatile part of its own (`hasVolatile`: its qualifier and its
  array elements'). The subobject also does not inherit the qualifier
  (`inheritsVol` false), or it is a structure or union.
  - A scalar or array that inherits it (a member of `volatile struct S`)
    is zeroed by volatile writes instead (`initZeroVol`, `initZeroSplit`).
  - A complex or `nullptr_t` scalar never inherits it (`inheritsVol`),
    so it is zeroed by this plain write even inside a volatile object.
  - A structure or union whose own type is not volatile is zeroed by this
    one plain write, even inside a volatile object or with a volatile
    member at some depth (an omitted member `t` of `struct S { struct T {
    volatile int x; } t; }`, issue #1498). There is no split of a
    structure or union into its members' zero steps yet, so the zeroing
    of its volatile members has no event (docs/C-SEMANTICS.md, *Known
    imprecisions*). A structure declared `volatile` itself fails
    `hasVolatile` and has no zero rule. -/
  | initZero {b ty path rest k a stk m off sty n blk} :
      subobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = some (off, sty) → hasVolatile sty = false →
      (inheritsVol (L.comps a.unit) ty path.toList sty = false ∨ ∃ c, sty.ty = .composite c) →
      objSize L.target (L.comps a.unit) (L.enums a.unit) sty.ty = some n → m.blocks b = some blk → blk.alive → off + n ≤ blk.size →
      Step (.stmt .null (.initRest b ty (.zero path :: rest) k) a stk m) none
        (.stmt .null (.initRest b ty rest k) a stk
          (m.update b (Mem.setBytes blk off (List.replicate n (.int 0)))))
  /-- Zero initialisation of a volatile scalar subobject (an element of a
  volatile array with fewer initialisers), or of one inside a volatile
  object (`volAbove`: a member of `volatile struct S`, C17 6.5.2.3p3): a
  volatile write of zero, with
  its event, at the subobject's address (revealed), in list order as every
  step is. Not of a complex subobject, whose volatile accesses have no
  event yet (outside the domain, `VolRedex`). An unqualified complex
  subobject inside a volatile object, of a supported layout, is zeroed by
  `initZero` (`inheritsVol` is false for it). A declared volatile one has
  no zero rule, and neither has a baseline `long double _Complex`, which
  has no size. Nor has a volatile `nullptr_t` subobject, as its explicit
  initialisation has none (`initNullptr`; *Small constructs*). -/
  | initZeroVol {b ty path rest k a stk m off sty n blk m₁ base w} :
      subobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = some (off, sty) →
      (sty.quals.volatile = true ∨ volAbove (L.comps a.unit) ty path.toList = true) →
      ¬ IsCplx L.target sty.ty →
      objSize L.target (L.comps a.unit) (L.enums a.unit) sty.ty = some n → m.blocks b = some blk → blk.alive → off + n ≤ blk.size →
      (scalarSize L.target (L.enums a.unit) sty.ty).map (8 * ·) = some w →
      (m.update b (Mem.setBytes blk off (List.replicate n (.int 0)))).Reveal b m₁ base → sty.ty ≠ .nullptr →
      Step (.stmt .null (.initRest b ty (.zero path :: rest) k) a stk m) (some (.vol true (base + off) (.mk w 0)))
        (.stmt .null (.initRest b ty rest k) a (recordEv stk (.vol true (base + off) (.mk w 0))) m₁)
  /-- The resource fallback of `initZeroVol` (explicit restriction:
  docs/C-SEMANTICS.md, *Restrictions*, 1 (b); issue #309). -/
  | initZeroVolUB {b ty path rest k a stk m off sty n blk w} :
      subobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = some (off, sty) →
      (sty.quals.volatile = true ∨ volAbove (L.comps a.unit) ty path.toList = true) →
      ¬ IsCplx L.target sty.ty → objSize L.target (L.comps a.unit) (L.enums a.unit) sty.ty = some n → m.blocks b = some blk →
      blk.alive → off + n ≤ blk.size → (scalarSize L.target (L.enums a.unit) sty.ty).map (8 * ·) = some w → sty.ty ≠ .nullptr →
      (¬ ∃ m₁ base, (m.update b (Mem.setBytes blk off (List.replicate n (.int 0)))).Reveal b m₁ base) →
      Step (.stmt .null (.initRest b ty (.zero path :: rest) k) a stk m) none .wrong
  /-- Zero initialisation of an array with volatile parts (`volatile int
  a[2] = {}`), or inside a volatile object (`volAbove`: an `int a[2]`
  member of `volatile struct S`): the zero initialisation of each
  element in turn, in its
  place (6.7.9p10 zeroes each element; each volatile scalar's is then
  its own volatile write, `initZeroVol`, in order). A zero step over a
  structure or union is not split. If its own type is not volatile,
  `initZero` zeroes it by one plain write, even with volatile parts or
  inside a volatile object (no slice construct makes one). An array of
  explicitly volatile structures is split here, and then its first
  element has no zero rule. -/
  | initZeroSplit {b ty path rest k a stk m off sty q n} :
      subobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = some (off, sty) → sty.ty = .array q (.fixed n) →
      (hasVolatile sty = true ∨ volAbove (L.comps a.unit) ty path.toList = true) →
      Step (.stmt .null (.initRest b ty (.zero path :: rest) k) a stk m) none
        (.stmt .null (.initRest b ty ((List.range n).map (fun j => .zero (path.push (.element j))) ++ rest) k) a stk m)
  -- String literals (the strings slice).
  /-- An array initialised from a string literal (C11 6.7.9p14 for a
  character array and a character or UTF-8 literal, p15 for an array of
  `wchar_t`, `char16_t` or `char32_t` and the wide literal of its prefix,
  which the frontend checks; the frontend's `InitStep.string path units
  count`): successive code units
  of the literal initialise the elements, the terminating null included
  if there is room, and the elements left over are zero (6.7.9p21, as
  for static storage, 6.7.9p10), all in one step, as `initZero` writes
  (`strInitBytes`). The frontend gives `count`, the number of units
  copied: all of them, or `n` when the literal (null included) is longer
  than the array of `n` elements. Only the terminating null may be
  dropped (`char s[3] = "abc"`); a longer literal violates the constraint
  of 6.7.9p2 and has no rule, nor has an array with a volatile part or
  inside a volatile object (`volAbove`: a member of `volatile struct S
  x`; a refusal: its elements' writes would be volatile accesses, in
  order, which this rule does not make; docs/C-SEMANTICS.md, *String
  literals*). The array's element type is an integer type, whose width
  each unit takes. -/
  | initString {b ty path units count rest k a stk m off sty q n ek blk} :
      subobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = some (off, sty) → sty.ty = .array q (.fixed n) →
      q.ty = .int ek → hasVolatile sty = false → volAbove (L.comps a.unit) ty path.toList = false →
      count = min n units.size → units.size ≤ n + 1 →
      m.blocks b = some blk → blk.alive → off + n * unitSize L.target ek ≤ blk.size →
      Step (.stmt .null (.initRest b ty (.string path units count :: rest) k) a stk m) none
        (.stmt .null (.initRest b ty rest k) a stk
          (m.update b (Mem.setBytes blk off (strInitBytes (unitSize L.target ek) units count n))))
  -- Bit-fields (docs/C-SEMANTICS.md, *Bit-fields*).
  /-- The store step of a bit-field member (`bfSubobject`): evaluate its
  initialiser, then write it to the field (`initBFV`). The object may be
  `const`: initialisation is no modification (6.7.3p6). -/
  | initStoreBF {b ty path e rest k a stk m off bf} :
      bfSubobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = some (off, bf) →
      Step (.stmt .null (.initRest b ty (.store path e :: rest) k) a stk m) none
        (.expr (.src e) (.initBF b off bf (bfFromFloat e)) (.initRest b ty rest k) a stk m)
  /-- The zero step of a bit-field member (C17 6.7.9p10, p21: a member
  not explicitly initialised): the field becomes zero. -/
  | initZeroBF {b ty path rest k a stk m off bf m'} :
      bfSubobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = some (off, bf) → BFInit m b off bf →
      m.BFWrite bf b off 0 m' →
      Step (.stmt .null (.initRest b ty (.zero path :: rest) k) a stk m) none
        (.stmt .null (.initRest b ty rest k) a stk m')
  /-- The resource fallback of `initZeroBF` (explicit restriction:
  docs/C-SEMANTICS.md, *Restrictions*, 1 (b); issue #309). -/
  | initZeroBFUB {b ty path rest k a stk m off bf} :
      bfSubobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = some (off, bf) → BFInit m b off bf →
      (∀ blk, m.blocks b = some blk → m.FragsInBlock (bfKept bf 0 (Mem.bfBytes blk bf off))) →
      (¬ ∃ m', m.BFWrite bf b off 0 m') →
      Step (.stmt .null (.initRest b ty (.zero path :: rest) k) a stk m) none .wrong
  /-- A bit-field's initialiser, already converted to the field's declared
  type, is written in the field's width (`Mem.BFWrite`, as by
  assignment, `Red.bfAssign`); a floating initialiser (`fl`,
  `bfFromFloat`) must fit the field's width (6.3.1.4p1). -/
  | initBFV {x fp b off bf fl k a stk m m'} : BFInit m b off bf → (fl = true → bfWrap bf x = x) →
      m.BFWrite bf b off x m' →
      Step (.expr (.val (.int x) fp) (.initBF b off bf fl) k a stk m) none (.stmt .null k a stk m')
  /-- An indeterminate initialiser of a bit-field (`bfIndetVal`), which
  the frontend gives without a conversion when it has the field's
  declared type: copied, as `Red.bfAssignIndet` does, the field's bits
  taking an arbitrary value of its width (a model choice, more defined
  than C). -/
  | initBFIndet {v fp b off bf fl k a stk m x m'} : bfIndetVal v = true → BFInit m b off bf →
      bfWrap bf x = x → m.BFWrite bf b off x m' →
      Step (.expr (.val v fp) (.initBF b off bf fl) k a stk m) none (.stmt .null k a stk m')
  /-- A bit-field initialiser that cannot be written is undefined: the
  missing value of a call (6.9.1p12), a floating value that does not fit
  the field's width (6.3.1.4p1), or a value with no store (`BFInit`). -/
  | initBFUB {v fp b off bf fl k a stk m} :
      (¬ ∃ x m', v = .int x ∧ BFInit m b off bf ∧ (fl = true → bfWrap bf x = x) ∧ m.BFWrite bf b off x m') →
      (bfIndetVal v = true → ¬ ∃ x m', BFInit m b off bf ∧ bfWrap bf x = x ∧ m.BFWrite bf b off x m') →
      Step (.expr (.val v fp) (.initBF b off bf fl) k a stk m) none .wrong
  -- The order of an initialiser list's values (docs/C-SEMANTICS.md, *The
  -- order of an initialiser's writes*; issue #688).
  /-- The value of any remaining store, the first included, is evaluated
  before the steps ahead of it and held (C17 6.7.9p23: the evaluations
  of the initialiser list's values are indeterminately sequenced with
  respect to one another, and need not follow the order of the
  initialisations, its footnote; each is a full expression, 6.8p4, so
  they do not interleave). Its store waits for its turn (`initHold`,
  `initHoldV`, `initSlotsHeld`): the initialisation still occurs in list
  order (p19). Holding the first store's value lets later values be
  evaluated before its write. Taking the first remaining step instead
  (`initStore`) is list order, one of the orders p23 allows; a single
  remaining step has nothing to be reordered with and only that. Only a
  store with a destination is evaluated early (`InitStoreOK`; its write's
  restrictions apply at its turn), and none
  while a store that assigns a GNU range designator's temporary is still
  to be evaluated (`RangeTemp`: the later stores of the range read the
  temporary, so they come after it, as for a compound literal,
  `Red.litStart`). A value whose outermost node is the frontend's implicit
  conversion as if by assignment (`convAtWrite`) is evaluated
  early only as the head step: the conversion belongs to its
  write, and evaluated behind an earlier pending write it could fail
  where no C17 order converts it (issue #812). -/
  | initEarly {b ty s₀ s₁ rest pre path e post k a stk m} : s₀ :: s₁ :: rest = pre ++ .store path e :: post →
      InitStoreOK L.target (L.comps a.unit) (L.enums a.unit) ty path → ¬ RangeTemp (s₀ :: s₁ :: rest) →
      (convAtWrite e = true → pre = []) →
      Step (.stmt .null (.initRest b ty (s₀ :: s₁ :: rest) k) a stk m) none
        (.expr (.src e) (.initHold b ty (pre.map .step) path e (post.map .step)) k a stk m)
  /-- `initEarly` among the remaining slots: the value of any store not
  yet evaluated, the first remaining slot's included, is evaluated, under
  `initEarly`'s premises (a converted value, `convAtWrite`, only as the
  first remaining slot's). -/
  | initSlotsEarly {b ty sl₀ sl₁ rest pre path e post k a stk m} :
      sl₀ :: sl₁ :: rest = pre ++ .step (.store path e) :: post → InitStoreOK L.target (L.comps a.unit) (L.enums a.unit) ty path →
      ¬ RangeTemp (InitSlot.pendingSteps (sl₀ :: sl₁ :: rest)) → (convAtWrite e = true → pre = []) →
      Step (.stmt .null (.initSlots b ty (sl₀ :: sl₁ :: rest) k) a stk m) none
        (.expr (.src e) (.initHold b ty pre path e post) k a stk m)
  /-- The value evaluated early is held in its slot, with its full
  expression's footprint. -/
  | initHoldV {v fp b ty pre path e post k a stk m} :
      Step (.expr (.val v fp) (.initHold b ty pre path e post) k a stk m) none
        (.stmt .null (.initSlots b ty (pre ++ .held path e v fp :: post) k) a stk m)
  /-- The first remaining slot, a step not yet taken: it is taken as the
  first step of `initRest` is (`initStore` to `initZeroBFUB`), then the
  rest of the slots. -/
  | initSlotsStep {b ty s rest k a stk m} :
      Step (.stmt .null (.initSlots b ty (.step s :: rest) k) a stk m) none
        (.stmt .null (.initRest b ty [s] (.initSlots b ty rest k)) a stk m)
  /-- The first remaining slot, a store whose value is held: the value is
  stored into its subobject, as by `initStore` once evaluated (at the
  type `inheritVol` gives). -/
  | initSlotsHeld {b ty path e v fp rest k a stk m off sty} :
      subobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = some (off, sty) →
      Step (.stmt .null (.initSlots b ty (.held path e v fp :: rest) k) a stk m) none
        (.expr (.val v fp) (.init b off (inheritVol (L.comps a.unit) ty path.toList sty)) (.initSlots b ty rest k) a stk m)
  /-- The first remaining slot, a store to a bit-field whose value is
  held: written as by `initStoreBF` once evaluated. -/
  | initSlotsHeldBF {b ty path e v fp rest k a stk m off bf} :
      bfSubobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = some (off, bf) →
      Step (.stmt .null (.initSlots b ty (.held path e v fp :: rest) k) a stk m) none
        (.expr (.val v fp) (.initBF b off bf (bfFromFloat e)) (.initSlots b ty rest k) a stk m)
  /-- `initZeroSplit` for the first remaining slot: the zero steps of the
  elements take its place among the slots, so that a value may still be
  evaluated between their writes (6.7.9p23). -/
  | initSlotsSplit {b ty path rest k a stk m off sty q n} :
      subobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = some (off, sty) → sty.ty = .array q (.fixed n) →
      (hasVolatile sty = true ∨ volAbove (L.comps a.unit) ty path.toList = true) →
      Step (.stmt .null (.initSlots b ty (.step (.zero path) :: rest) k) a stk m) none
        (.stmt .null (.initSlots b ty
          ((List.range n).map (fun j => .step (.zero (path.push (.element j)))) ++ rest) k) a stk m)
  /-- No slot remains: the initialisation is done. -/
  | initSlotsNil {b ty k a stk m} : Step (.stmt .null (.initSlots b ty [] k) a stk m) none (.stmt .null k a stk m)
  | iteS {c t e k a stk m} : Step (.stmt (.ite c t e) k a stk m) none (.expr (.src c) (.ite t e) k a stk m)
  | whileS {c body k a stk m} : Step (.stmt (.while c body) k a stk m) none
      (.expr (.src c) (.whileCond c body) k a stk m)
  | doS {body c k a stk m} : Step (.stmt (.doWhile body c) k a stk m) none (.stmt body (.loopDo body c k) a stk m)
  | forS {c step body i k a stk m} : Step (.stmt (.for (some c) step body i) k a stk m) none
      (.expr (.src c) (.forCond (some c) step body i) k a stk m)
  /-- An omitted condition of a `for` is a nonzero constant (C11 6.8.5.3p2). -/
  | forNone {step body i k a stk m} : Step (.stmt (.for none step body i) k a stk m) none
      (.stmt body (.loopFor none step body i k) a stk m)
  | breakS {k a stk m bs k'} : k.breakOut = some (bs, k') →
      Step (.stmt .break k a stk m) none (.stmt .null k' a stk (m.freeAll bs))
  | continueS {k a stk m bs k'} : k.continueAt = some (bs, k') →
      Step (.stmt .continue k a stk m) none (.stmt .null k' a stk (m.freeAll bs))
  | retNone {k a stk m} : Step (.stmt (.ret none) k a stk m) none (.ret .void k a stk m)
  | retSome {e k a stk m} : Step (.stmt (.ret (some e)) k a stk m) none (.expr (.src e) .ret k a stk m)
  /-- `switch (e) body` (C11 6.8.4.2): the controlling expression is a
  full expression (6.8p4). -/
  | switchS {e body k a stk m} : Step (.stmt (.switch e body) k a stk m) none
      (.expr (.src e) (.switchCond body) k a stk m)
  /-- A labelled statement runs its statement: labels do not alter the
  flow of control (6.8.1p4), so a `case` or `default` label reached in
  order falls through to its statement, as a `goto`'s label does. -/
  | labelS {l s k a stk m} : Step (.stmt (.label l s) k a stk m) none (.stmt s k a stk m)
  | caseS {lo hi s k a stk m} : Step (.stmt (.case lo hi s) k a stk m) none (.stmt s k a stk m)
  | defaultS {s k a stk m} : Step (.stmt (.default s) k a stk m) none (.stmt s k a stk m)
  /-- The end of a `switch` body. -/
  | nullSwitch {k a stk m} : Step (.stmt .null (.endSwitch k) a stk m) none (.stmt .null k a stk m)
  /-- `goto l` (6.8.6.1) to the statement labelled `l` in the statement
  the function runs (`seek`): its body, or `volEntry`'s block around it
  for a function with volatile parameters. It first leaves the blocks
  that do not enclose that statement: their objects' lifetimes end
  (6.2.4p6), the innermost first, and the `goto` continues from the part
  of the path it keeps (`keptPart`). -/
  | gotoLeave {l k a stk m fs t k₁ rest} : seek (.label l) (if hasVolParam a.body then volEntry a.body else a.body.body) = some (fs, t) →
      keptPart a k.scopes fs k.base = (k₁, rest) → (∃ b ∈ k.scopes, b ∉ k₁.scopes) →
      Step (.stmt (.goto l) k a stk m) none
        (.stmt (.goto l) k₁ a stk (m.freeAll (k.scopes.filter (· ∉ k₁.scopes))))
  /-- `goto l` that leaves no block enters the rest of the path to its
  target (`Enter`): the blocks it enters begin, with new instances of
  their objects, of indeterminate value; the blocks it neither leaves
  nor enters keep theirs. Control continues at the labelled statement
  (6.8.6.1p2). A jump into the scope of an identifier of variably
  modified type is a constraint violation (6.8.6.1p1). This rule does not
  check it: it relies on the frontend's validation, which rejects such a
  jump except over a typedef that sets no bound (docs/C-SEMANTICS.md,
  *Variable length arrays and `alloca`*; lean-c-frontend#150), and it
  follows any path the tree gives. -/
  | gotoS {l k a stk m fs t k₁ rest a' m' k'} : seek (.label l) (if hasVolParam a.body then volEntry a.body else a.body.body) = some (fs, t) →
      keptPart a k.scopes fs k.base = (k₁, rest) → (∀ b ∈ k.scopes, b ∈ k₁.scopes) →
      Enter L a m rest k₁ a' m' k' → Step (.stmt (.goto l) k a stk m) none (.stmt t k' a' stk m')
  /-- A `goto` into blocks whose objects cannot be placed (explicit
  restriction, as `blockUB`). -/
  | gotoUB {l k a stk m fs t k₁ rest} : seek (.label l) (if hasVolParam a.body then volEntry a.body else a.body.body) = some (fs, t) →
      keptPart a k.scopes fs k.base = (k₁, rest) → (∀ b ∈ k.scopes, b ∈ k₁.scopes) → PathSized L a rest →
      (¬ ∃ a' m' k', Enter L a m rest k₁ a' m' k') → Step (.stmt (.goto l) k a stk m) none .wrong
  -- Variable length arrays and `alloca` (docs/C-SEMANTICS.md, *Variable
  -- length arrays and `alloca`*; lean-c-frontend `docs/AST.md`, *Variably
  -- modified types*).
  /-- The size expression of a variable length array declarator is
  evaluated where the declarator is reached (C11 6.7.6.2p5, 6.8p3), for
  the hidden bound object `bnd`, each bound on its own, settled before the
  next: a frontend and model choice. C17 does not make a size expression
  a full expression (6.8p4 excludes declarators); the sequence point is at
  the end of the full declarator (6.7.6p3), so `int a[n++][n++];` is
  undefined in C17 and not here (docs/C-SEMANTICS.md). -/
  | vlaBoundS {bnd e k a stk m b lv} : a.locals bnd = some b → a.localVar bnd = some lv →
      Step (.stmt (.vlaBound bnd e) k a stk m) none (.expr (.src e) (.vlaBound b lv.type) k a stk m)
  /-- A positive size is stored in the bound object, converted to its type
  `size_t` (lean-c-frontend `docs/AST.md`: the bound holds the value
  converted). -/
  | vlaBoundV {n fp b ty k a stk m kb c al m'} : 0 < n → ty.ty = .int kb → InRange L.target kb n →
      accessOf L.target (L.enums a.unit) ty = some (c, al) →
      m.Initialise c al (.blk b 0 .whole) (.int (convInt L.target kb n)) b 0 m' →
      Step (.expr (.val (.int n) fp) (.vlaBound b ty) k a stk m) none (.stmt .null k a stk m')
  /-- A size that is not positive is undefined (C11 6.7.6.2p5: "each time
  it is evaluated it shall have a value greater than zero"), as is one
  that `size_t` cannot hold (lean-c-frontend `docs/AST.md`, *Variably
  modified types*) and an indeterminate one (docs/C-SEMANTICS.md,
  *Uninitialised reads*). -/
  | vlaBoundUB {v fp b ty k a stk m kb} : ty.ty = .int kb → (∀ n, v = .int n → n ≤ 0 ∨ ¬ InRange L.target kb n) →
      Step (.expr (.val v fp) (.vlaBound b ty) k a stk m) none .wrong
  /-- The declaration of a variable length array is reached: its size, the
  frontend's canonical size expression of its type (from the saved
  bounds, in `size_t`), is evaluated as a full expression. -/
  | vlaAllocS {x e al k a stk m} :
      Step (.stmt (.vlaAlloc x e al) k a stk m) none (.expr (.src e) (.vlaAlloc x al) k a stk m)
  /-- The lifetime of a variable length array begins at its declaration
  (C11 6.2.4p7): a new block of the computed size, with indeterminate
  contents (6.2.4p6, 6.7.9p10), of the declared type with its lengths
  instantiated (`vlaTy`), read-only if its element type is `const`
  at any depth (`Block.ConstAt` of the instantiated type), aligned to at least 16 (`vlaAlign`, System V AMD64 ABI
  §3.1.2), its volatile bits those of the instantiated type
  (`Block.VolatileAt`; the extra byte of an array of no bytes,
  `vlaBytes`, is no element's and is never volatile), which the
  activation now gives to `x`. -/
  | vlaAllocV {s fp x al k a stk m lv} : a.localVar x = some lv →
      VlaSizeOk L a m lv.type.ty s →
      (∃ pl, Mem.Consistent (m.alloc (vlaBytes s) (vlaAlign al) (L.declTy a.unit (vlaTy a m lv.type)) (.object true) .unit false).1 pl) →
      Step (.expr (.val (.int s) fp) (.vlaAlloc x al) k a stk m) none
        (.stmt .null k (a.bind x (m.alloc (vlaBytes s) (vlaAlign al) (L.declTy a.unit (vlaTy a m lv.type)) (.object true) .unit false).2) stk
          (m.alloc (vlaBytes s) (vlaAlign al) (L.declTy a.unit (vlaTy a m lv.type)) (.object true) .unit false).1)
  /-- An undefined allocation of a variable length array (see the
  premises, `VlaSizeOk` and `VlaSizeKnown`; explicit restriction:
  docs/C-SEMANTICS.md, *Restrictions*, 1 (a); PLAN.md, *Finite
  stack*). -/
  | vlaAllocUB {v fp x al k a stk m lv} : a.localVar x = some lv → VlaSizeKnown L a m lv.type.ty →
      (¬ ∃ s, v = .int s ∧ VlaSizeOk L a m lv.type.ty s ∧
        ∃ pl, Mem.Consistent (m.alloc (vlaBytes s) (vlaAlign al) (L.declTy a.unit (vlaTy a m lv.type)) (.object true) .unit false).1 pl) →
      Step (.expr (.val v fp) (.vlaAlloc x al) k a stk m) none .wrong
  /-- The end of a block that allocated the variable length arrays `names`:
  execution leaves their scope, and their lifetimes end (C11 6.2.4p7). -/
  | vlaFreeS {names k a stk m bs} : names.toList.mapM a.locals = some bs →
      Step (.stmt (.vlaFree names) k a stk m) none (.stmt .null k a stk (m.freeAll bs))
  /-- A jump (`goto`, `break`, `continue`, `return`) out of the scope of
  the variable length arrays `names` (C11 6.2.4p7: their lifetimes end
  when execution leaves the scope): their blocks join the continuation as
  a block left by the jump, so the jump frees them as it frees the blocks
  it leaves (`breakOut`, `continueAt`, `gotoLeave`), and a `return` after
  evaluating its value and checking it (`retInternal`, `retOut`), as for
  any automatic object. They are live objects (they are in scope; the
  premise records it, so that the continuation's blocks stay objects). -/
  | vlaExitS {names j k a stk m bs} : names.toList.mapM a.locals = some bs → (∀ b ∈ bs, m.isLiveObject b) →
      Step (.stmt (.vlaExit names j) k a stk m) none (.stmt j (.endBlock bs k) a stk m)
  /-- The declaration of an object of variably modified type that is not a
  variable length array (a pointer to one), or of a block-scope `static`
  one: nothing happens at run time (its bounds were set before it). -/
  | vmDeclS {x k a stk m} : Step (.stmt (.vmDecl x) k a stk m) none (.stmt .null k a stk m)
  | vmStaticS {g t k a stk m} : Step (.stmt (.vmStatic g t) k a stk m) none (.stmt .null k a stk m)
  /-- `__builtin_alloca(n)` (GCC manual, *Other Builtins*;
  lean-c-frontend#365's node, `IsAlloca`): a new object
  of `n` bytes, indeterminate, with no declared type and so no volatile
  bytes, aligned to `allocaAlign`, whose lifetime
  ends when the activation returns (`Cont.addBase`); the value is a
  pointer to its first byte. `n = 0` gives a block of one byte
  (`vlaBytes`): a pointer of its own, not null. A
  function call in GCC's manual, it is sequenced as one: its operand's
  accesses are settled, by the call (C17 6.5.2.2p10,
  `Footprint.settleCall`, as in `Step.retInternal`), and so are the
  evaluated first operands of the sequenced operators around it
  (`PlugRet`: `x += (x = 3, __builtin_alloca(1) != 0)` is defined); and,
  as `Step.call`, it does not start while a read-modify-write has made
  its read and not its store (`RExpr.rmwOpen`; C17 6.5.2.4p2,
  6.5.16.2p3). -/
  | alloca {e b args nm fe ty n fp e' c k a stk m} : ¬ ExprConflict e → IsAlloca b → e.rmwOpen = false →
      PlugRet e (.op (.builtin b args nm fe) ty [.val (.int n) fp])
        (.val (.ptr (.blk (m.alloc (vlaBytes n) allocaAlign .untyped (.object true) .unit false).2 0 .whole)) fp.settleCall) e' →
      (∃ pl, Mem.Consistent (m.alloc (vlaBytes n) allocaAlign .untyped (.object true) .unit false).1 pl) →
      Step (.expr e c k a stk m) none (.expr e' c (k.addBase (m.alloc (vlaBytes n) allocaAlign .untyped (.object true) .unit false).2) a stk
        (m.alloc (vlaBytes n) allocaAlign .untyped (.object true) .unit false).1)
  /-- An undefined `alloca` (see the premises; explicit restriction, as
  `vlaAllocUB`), once it could start (`RExpr.rmwOpen`, as `Step.alloca`). -/
  | allocaUB {e b args nm fe ty kids r' e' c k a stk m} : IsAlloca b →
      Plug e (.op (.builtin b args nm fe) ty kids) r' e' → (∀ k ∈ kids, k.done.isSome) →
      (¬ ∃ n fp, kids = [.val (.int n) fp] ∧ ∃ pl, Mem.Consistent (m.alloc (vlaBytes n) allocaAlign .untyped (.object true) .unit false).1 pl) →
      e.rmwOpen = false → Step (.expr e c k a stk m) none .wrong
  -- Expressions.
  /-- One redex step, at any evaluable position; a builtin's value fills
  its position as a returning call's does (`PlugRed`). -/
  | exprStep {e r r' e' c k a stk m m'} : ¬ ExprConflict e → PlugRed e r r' e' → Red ⟨L, a⟩ r m r' m' →
      Step (.expr e c k a stk m) none (.expr e' c k a stk m')
  /-- A redex of the slice with no step is undefined (see each `Red` rule). -/
  | exprUB {e r r' e' c k a stk m} : Plug e r r' e' → RedInSlice L.target (L.enums a.unit) r →
      (¬ ∃ r'' m', Red ⟨L, a⟩ r m r'' m') → Step (.expr e c k a stk m) none .wrong
  /-- A redex that may be undefined although it has a step (`RedUB`: a
  placement that puts a converted pointer out of the integer type's
  range, C11 6.3.2.3p6). -/
  | exprUBSome {e r r' e' c k a stk m} : Plug e r r' e' → RedUB ⟨L, a⟩ r m → Step (.expr e c k a stk m) none .wrong
  /-- Two unsequenced operands of a node at an evaluable position have
  made conflicting accesses (C11 6.5p2, `ExprConflict`): undefined as soon
  as they are made, before the operands are values, so before any later
  call in them (`(i++, f()) + (i++, g())` is undefined before `f` or `g`
  is called, after both increments). Once a conflict is there, nothing
  else happens in the expression: no redex steps and no call is made
  (`exprStep` and `call` need `¬ ExprConflict`), so `(i++, stop()) +
  (i++, 0)` cannot call `stop` after both increments; the only step is
  to undefined behaviour. -/
  | exprConflictUB {e c k a stk m} : ExprConflict e → Step (.expr e c k a stk m) none .wrong
  /-- A call starts (`CallStep`) unless a read-modify-write in another
  operand has made its read and not its store (`RExpr.rmwOpen`: a pending
  store of `++`, `--` or a compound assignment, or a compound's held
  read), C17 6.5.2.4p2, 6.5.16.2p3: with respect to the call it is a
  single evaluation (docs/C-SEMANTICS.md, *Deferred stores and early
  reads*). That store is made first (`Red.pendFire`), or the held read
  given up (`Red.compoundDrop`). -/
  | call {e c k a stk m l s} : ¬ ExprConflict e → CallStep L E log e c k a stk m l s → e.rmwOpen = false →
      Step (.expr e c k a stk m) l s
  /-- `__builtin_trap()` at an evaluable position: the program traps, an
  abnormal termination (GCC's documentation: the program aborts
  abnormally, by an instruction that traps), which `Beh.trap` observes.
  As for the other redexes, not once a conflict is there. -/
  | trap {e nm fe ty r' e' c k a stk m} : ¬ ExprConflict e → Plug e (.op (.builtin .trap ⟨[]⟩ nm fe) ty []) r' e' →
      Step (.expr e c k a stk m) none .trapped
  /-- A volatile access (`VolStep`), at any evaluable position: its event,
  recorded for the contract of the innermost pending external call or
  `asm` block, if any (`recordEv`: the access is made during it, in a
  callback). -/
  | vol {e r r' e' c k a stk m m' ev} : ¬ ExprConflict e → Plug e r r' e' → VolStep L a r m ev r' m' →
      Step (.expr e c k a stk m) (some ev) (.expr e' c k a (recordEv stk ev) m')
  /-- A volatile access with no step is undefined (the cases of
  `VolStep`), as is one with no step once more addresses are revealed,
  or the byte it reads as a character is picked (`RevealPick`: in the
  executions with that placement or byte, as `RedUB.placed` and
  `RedUB.picked` have it for the access's ordinary counterpart, so a
  volatile `_Bool` read of a pointer fragment whose address makes the
  byte 2 is undefined). -/
  | volUB {e r r' e' c k a stk m m₁} : Plug e r r' e' → VolRedex L.target (L.enums a.unit) r → RevealPick L.target (L.enums a.unit) r m m₁ →
      (¬ ∃ ev r'' m', VolStep L a r m₁ ev r'' m') → Step (.expr e c k a stk m) none .wrong
  -- Atomics (docs/C-SEMANTICS.md, *Atomics*; `VerifiedCCSpec/C/Atomic.lean`).
  /-- An atomic operation (`AtomicStep`), at any evaluable position. With
  one thread it is silent: its label (`AtomicAcc`: the access with its
  memory order) is for the concurrency milestone, and is dropped here.
  Its result fills its place as a call's return does (`PlugRet`, as
  `retInternal`): the operation is sequenced like a call of the generic
  function (*Sequencing*), so the first operand of a sequenced operator
  around it is settled by it, and `i += (i = 1, atomic_load(&x))` is
  defined. As for a call, not while a read-modify-write in another
  operand has made its read and not its store (`RExpr.rmwOpen`,
  `Step.call`; docs/C-SEMANTICS.md, *Deferred stores and early reads*).
  Not when its access hits a volatile bit (`AtomicAcc.VolHit`): that
  access is volatile, with an event (`atomicVol`). -/
  | atomic {e r r' e' c k a stk m m' acc} : ¬ ExprConflict e → PlugRet e r r' e' → ¬ AtomicVolRedex r →
      AtomicStep ⟨L, a⟩ r m acc r' m' → e.rmwOpen = false → ¬ acc.VolHit m →
      Step (.expr e c k a stk m) none (.expr e' c k a stk m')
  /-- An atomic access that is a volatile one (`AtomicVolStep`: through a
  volatile lvalue, or hitting a volatile bit): the
  atomic access and its volatile event, in one step, recorded as
  `Step.vol` records its event; its result fills its place as for
  `atomic` (`PlugRet`), and not while a read-modify-write is in progress,
  as for `atomic`. -/
  | atomicVol {e r r' e' c k a stk m m' ev} : ¬ ExprConflict e → PlugRet e r r' e' → AtomicVolStep L a r m ev r' m' →
      e.rmwOpen = false → Step (.expr e c k a stk m) (some ev) (.expr e' c k a (recordEv stk ev) m')
  /-- An atomic operation of the semantics with no step is undefined (the
  cases of `AtomicStep`: an order the operation does not allow, an
  access that is undefined, an arithmetic result that is), also once
  more addresses are revealed (`Mem.RevealMore`, as for `RedUB.placed`:
  an `_Atomic int` read of a pointer's bytes, then an overflowing `+= 1`,
  in the executions with that placement). Not while a read-modify-write
  is in progress (`RExpr.rmwOpen`): the operation, which does not start
  then (`atomic`), is not judged on the memory between its read and its
  store. -/
  | atomicUB {e r r' e' c k a stk m m₁} : Plug e r r' e' → AtomicRedex L.target (L.enums a.unit) r → ¬ AtomicVolRedex r →
      Mem.RevealMore m m₁ → (¬ ∃ acc r'' m', AtomicStep ⟨L, a⟩ r m₁ acc r'' m') → e.rmwOpen = false →
      Step (.expr e c k a stk m) none .wrong
  /-- The same for a volatile atomic load or store (`AtomicVolStep`, as
  `Step.volUB`), and not while a read-modify-write is in progress. -/
  | atomicVolUB {e r r' e' c k a stk m m₁} : Plug e r r' e' → AtomicRedex L.target (L.enums a.unit) r → AtomicVolRedex r →
      Mem.RevealMore m m₁ → (¬ ∃ ev r'' m', AtomicVolStep L a r m₁ ev r'' m') → e.rmwOpen = false →
      Step (.expr e c k a stk m) none .wrong
  /-- An atomic operation through a non-volatile lvalue with an outcome
  (`AtomicStep`, also once more addresses are revealed, as for
  `atomicUB`) whose access hits a volatile bit (`AtomicAcc.VolHit`) and
  that has no event (`HitEv`: a value read or written has no ABI value,
  or the object no address, restriction 1 (b) as for `Step.volUB`),
  whether or not another outcome has one (a compare-exchange's success
  and its failure, or two picks of the bytes it reads), as
  `AtomicUBSome.casFailBack` judges each branch: undefined, as C17 has
  an access to an object defined `volatile` through a non-volatile
  lvalue (one whose qualifier a pointer cast removed; 6.7.3p7 (N1570's
  p6)), the hit's event being more defined than C17
  (`AtomicVolStep.hitLoad` and the others). Not while a
  read-modify-write is in progress. -/
  | atomicHitUB {e r r' e' c k a stk m m₁ acc r'' m'} : Plug e r r' e' → AtomicRedex L.target (L.enums a.unit) r →
      ¬ AtomicVolRedex r → Mem.RevealMore m m₁ → AtomicStep ⟨L, a⟩ r m₁ acc r'' m' → acc.VolHit m₁ →
      (¬ ∃ ev m'', HitEv L a r acc m' ev m'') → e.rmwOpen = false →
      Step (.expr e c k a stk m) none .wrong
  /-- An atomic operation that may be undefined although it has a step
  (`AtomicUBSome`: a floating read-modify-write with a result that does
  not convert back, a compare-exchange's undefined write-back, or its
  `*expected` read through a non-volatile lvalue of an object defined
  `volatile`), as `Step.exprUBSome`, and not while a read-modify-write
  is in progress. -/
  | atomicUBSome {e r r' e' c k a stk m} : Plug e r r' e' → AtomicUBSome ⟨L, a⟩ r m → e.rmwOpen = false →
      Step (.expr e c k a stk m) none .wrong
  /-- For when a call is undefined, see
  `CallStep`, `CallUBGuard`, `FltCallOut` and `VaCallOut` (C11 6.5.2.2p1,
  p6, p9, 6.3.2.3p8; the library's clause for a contract's precondition;
  docs/C-SEMANTICS.md, *Restrictions*, 1), and for a read-modify-write in
  progress, `RExpr.rmwOpen`. -/
  | callUB {e fn args fty gen ty kids r' e' c k a stk m} : Plug e (.op (.call fn args fty gen) ty kids) r' e' →
      ¬ FltCallOut L E log a.unit m args fty kids → ¬ VaCallOut L a.unit m args fty kids →
      CallUBGuard L E log a.unit m args fty kids →
      (∀ k ∈ kids, k.done.isSome) → (¬ ∃ l s, CallStep L E log e c k a stk m l s) → e.rmwOpen = false →
      Step (.expr e c k a stk m) none .wrong
  /-- A call to the environment's function whose contract's precondition
  fails (C11 4p2: the library clause that makes it undefined is the
  contract's) at the placement that sharing the arguments chose: undefined
  at that placement, whether or not another placement would satisfy it
  (the precondition sees the memory after the arguments are shared,
  `CallStep.external`, and a placement is not chosen to avoid undefined
  behaviour: docs/C-SEMANTICS.md, *Placements are not angelic*). Otherwise as
  `CallStep.external`, every argument having an ABI value too (the calls
  with a `long double` argument or result are `FltCallOut`'s, for which
  `ExtPreOK` judges the precondition), and, as for `Step.call`, no
  read-modify-write open (`RExpr.rmwOpen`). -/
  | callPreUB {e c k a stk m fn args fty gen ty kids e' p vs fps b s blk sym h t knr m₁ abis m₂ m₃} :
      Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e' →
      valsOf kids = some (.ptr p :: vs, fps) → NoConflict fps →
      m.norm p = .blk b 0 s → m.blocks b = some blk → blk.alive → blk.kind = .function none sym →
      ExtCallOK L E m a.unit sym fty (args.toList.map (·.ty.ty)) vs h t knr → noAbiTy L.target fty.ret.ty = false →
      (∀ x ∈ args.toList, noAbiTy L.target x.ty.ty = false) →
      ¬ VarAggs t.params.length (args.toList.map (·.ty.ty)) →
      ¬ (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m₃.histView log))
        (m₃.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (args.toList.map (·.ty.ty)) vs) m₃.sharedView →
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((args.toList.map (·.ty.ty)).zip vs) m₁ abis → abis.length = vs.length →
      m₁.ExposeClosure vs m₂ → m₂.RevealShared m₃ → e.rmwOpen = false →
      Step (.expr e c k a stk m) none .wrong
  /-- A call to the environment's function whose preparation fails for
  want of a placement (`ExtPrepShape` holds, `ExtPrep` does not, as for
  `CallStep.placeRefused`) and whose contract's precondition fails at
  every completion of the view at every shape (`ExtPreSome` does not
  hold; #1132): undefined, as at every placement the call could have
  been made, not refused: the premise is the failed precondition of the
  model's contract, which is undefined behaviour of C17 (4p2, 7.1.4p1)
  where a requirement of the standard corresponds to it, and the
  model's own otherwise (`maskSpec`'s). Otherwise as
  `Step.callPreUB`. -/
  | callPreCompUB {e c k a stk m fn args fty gen ty kids e' p vs fps b s blk sym h t knr} :
      Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e' →
      valsOf kids = some (.ptr p :: vs, fps) → NoConflict fps →
      m.norm p = .blk b 0 s → m.blocks b = some blk → blk.alive → blk.kind = .function none sym →
      ExtCallOK L E m a.unit sym fty (args.toList.map (·.ty.ty)) vs h t knr → noAbiTy L.target fty.ret.ty = false →
      (∀ x ∈ args.toList, noAbiTy L.target x.ty.ty = false) →
      ¬ VarAggs t.params.length (args.toList.map (·.ty.ty)) →
      ExtPrepShape L a.unit m (args.toList.map (·.ty.ty)) vs →
      ¬ ExtPrep L a.unit m (args.toList.map (·.ty.ty)) vs →
      ¬ ExtPreSome L E log a.unit sym m (args.toList.map (·.ty.ty)) vs → e.rmwOpen = false →
      Step (.expr e c k a stk m) none .wrong
  -- Full expressions.
  | discardV {v fp k a stk m} : Step (.expr (.val v fp) .discard k a stk m) none (.stmt .null k a stk m)
  /-- The end of a full expression that allocated temporaries for the
  results of calls returned in memory (`ExprCont.tmps`): their lifetimes
  end (C17 6.2.4p8: "when the evaluation of the containing full
  expression ... ends"), and they leave the activation's base
  (`Cont.dropBase`, undoing the `Cont.addBase` of `CallStep.internalMem`
  or `CallStep.externalMem`),
  before the value goes on to the full expression's own continuation. A
  value or a location (`RExpr.done`): an operand of an `asm` statement
  (GCC, *Extended Asm*), which the model gives its own lifetime boundary
  for temporaries, may be an lvalue. -/
  | tmpsEnd {r bs c k a stk m} : r.done.isSome →
      Step (.expr r (.tmps bs c) k a stk m) none (.expr r c (k.dropBase bs) a stk (m.freeAll bs))
  | discardL {p fp k a stk m} : Step (.expr (.loc p fp) .discard k a stk m) none (.stmt .null k a stk m)
  | iteV {v fp t e k a stk m b} : truth m v = some b →
      Step (.expr (.val v fp) (.ite t e) k a stk m) none (.stmt (if b then t else e) k a stk m)
  | whileV {v fp c body k a stk m b} : truth m v = some b →
      Step (.expr (.val v fp) (.whileCond c body) k a stk m) none
        (if b then .stmt body (.loopWhile c body k) a stk m else .stmt .null k a stk m)
  | doV {v fp body c k a stk m b} : truth m v = some b →
      Step (.expr (.val v fp) (.doCond body c) k a stk m) none
        (if b then .stmt (.doWhile body c) k a stk m else .stmt .null k a stk m)
  | forV {v fp cond step body i k a stk m b} : truth m v = some b →
      Step (.expr (.val v fp) (.forCond cond step body i) k a stk m) none
        (if b then .stmt body (.loopFor cond step body i k) a stk m else .stmt .null k a stk m)
  | forStepV {v fp cond step body i k a stk m} :
      Step (.expr (.val v fp) (.forStep cond step body i) k a stk m) none (.stmt (.for cond step body i) k a stk m)
  /-- The value `n` of a `switch`'s controlling expression jumps to
  the `case` label that matches it, or else to the `default` label
  (`selectCase`, C11 6.8.4.2p4, p5), entering the blocks on the way
  (`Enter`) inside the `switch` body, whose end `break` reaches
  (`Cont.endSwitch`, 6.8.6.3p2). -/
  | switchV {n fp body k a stk m fs t a' m' k'} : selectCase n body = some (fs, t) →
      Enter L a m fs (.endSwitch k) a' m' k' →
      Step (.expr (.val (.int n) fp) (.switchCond body) k a stk m) none (.stmt t k' a' stk m')
  /-- No `case` label matches and there is no `default` label: none of
  the body runs (6.8.4.2p5). -/
  | switchSkip {n fp body k a stk m} : selectCase n body = none →
      Step (.expr (.val (.int n) fp) (.switchCond body) k a stk m) none (.stmt .null k a stk m)
  /-- A jump into blocks whose objects cannot be placed (explicit
  restriction, as `blockUB`). -/
  | switchEnterUB {n fp body k a stk m fs t} : selectCase n body = some (fs, t) → PathSized L a fs →
      (¬ ∃ a' m' k', Enter L a m fs (.endSwitch k) a' m' k') →
      Step (.expr (.val (.int n) fp) (.switchCond body) k a stk m) none .wrong
  /-- A `switch` on what is not an integer is undefined: on an
  indeterminate value, as branching on one is (docs/C-SEMANTICS.md,
  *Uninitialised reads*), on the missing value of a call that reached the
  `}` of a non-`void` function (`.void`, C11 6.9.1p12), and on a pointer,
  which the constraint of C11 6.8.4.2p1 (an integer controlling
  expression) excludes from well-typed programs. -/
  | switchUB {v fp body k a stk m} : (∀ n, v ≠ .int n) →
      Step (.expr (.val v fp) (.switchCond body) k a stk m) none .wrong
  /-- Branching on an indeterminate value, or on a pointer to a dead
  object (C11 6.2.4p2), is undefined. -/
  | condUB {v fp c k a stk m} :
      ((∃ t e, c = .ite t e) ∨ (∃ c' b, c = .whileCond c' b) ∨ (∃ b c', c = .doCond b c') ∨
        ∃ x y z i, c = .forCond x y z i) → truth m v = none →
      Step (.expr (.val v fp) c k a stk m) none .wrong
  /-- `return e` (C11 6.8.6.4). Returning the missing value of a call
  that reached the `}` of a non-`void` function uses it (6.9.1p12), so
  it is undefined (`retMissingUB`). -/
  | retV {v fp k a stk m} : (v = .void → isVoid a.fn.type.ret.ty = true) →
      Step (.expr (.val v fp) .ret k a stk m) none (.ret v k a stk m)
  | retMissingUB {fp k a stk m} : isVoid a.fn.type.ret.ty = false →
      Step (.expr (.val .void fp) .ret k a stk m) none .wrong
  | initV {v fp b off ty k a stk m c al m'} : accessOf L.target (L.enums a.unit) ty = some (c, al) → ty.quals.volatile = false →
      m.Initialise c al (.blk b off .whole) v b off m' →
      Step (.expr (.val v fp) (.init b off ty) k a stk m) none (.stmt .null k a stk m')
  /-- The initialisation of a volatile scalar (subobject) is a volatile
  write (docs/C-SEMANTICS.md, *Volatile accesses*): it is stored as
  `initV` stores, then its event has the value as an ABI value
  (`VolAbi`, of the unqualified type: a `volatile _Atomic int` is written
  as an `int`; an initialisation is not an atomic operation, a concurrent
  access to the object being a data race, 7.17.2.1p3), at the address of
  the subobject, revealed. -/
  | initVol {v fp b off ty k a stk m c al m₁ base m₂ m₃ av} : accessOf L.target (L.enums a.unit) ty = some (c, al) →
      ty.quals.volatile = true → m.Initialise c al (.blk b off .whole) v b off m₁ → m₁.Reveal b m₂ base →
      VolAbi L.target (L.enums a.unit) m₂ ty.ty.nonAtomic v m₃ av →
      Step (.expr (.val v fp) (.init b off ty) k a stk m) (some (.vol true (base + off) av))
        (.stmt .null k a (recordEv stk (.vol true (base + off) av)) m₃)
  /-- An initialiser whose value cannot be stored is undefined (the
  missing value of a call, 6.9.1p12; the cases of `Mem.Initialise`). -/
  | initUB {v fp b off ty k a stk m c al} : accessOf L.target (L.enums a.unit) ty = some (c, al) →
      (¬ ∃ m', m.Initialise c al (.blk b off .whole) v b off m') →
      Step (.expr (.val v fp) (.init b off ty) k a stk m) none .wrong
  /-- The initialisation of a volatile object with a value that has no
  ABI value (an indeterminate value, a pointer to a dead object) is
  undefined, as storing it by assignment is (`VolStep.store`). A volatile
  complex object has no event yet: its initialisation is outside the
  domain (no rule), as its accesses are (`VolRedex`), ... -/
  | initVolUB {v fp b off ty k a stk m c al} : accessOf L.target (L.enums a.unit) ty = some (c, al) → ty.quals.volatile = true →
      ¬ IsCplx L.target ty.ty →
      (¬ ∃ m₁ base m₂ m₃ av, m.Initialise c al (.blk b off .whole) v b off m₁ ∧ m₁.Reveal b m₂ base ∧
        VolAbi L.target (L.enums a.unit) m₂ ty.ty.nonAtomic v m₃ av) →
      Step (.expr (.val v fp) (.init b off ty) k a stk m) none .wrong
  /-- ... except that initialising a volatile complex object with an
  indeterminate value is undefined, as storing one by assignment is
  (`RedUB.volCplxStore`; restriction 2, docs/C-SEMANTICS.md, *Volatile
  accesses*): `double _Complex x; volatile double _Complex y = *&x;`. -/
  | initVolCplxUB {v fp b off ty k a stk m c al} : accessOf L.target (L.enums a.unit) ty = some (c, al) →
      ty.quals.volatile = true → IsCplx L.target ty.ty → v.Indet →
      Step (.expr (.val v fp) (.init b off ty) k a stk m) none .wrong
  -- Structures and unions as values (milestone 4, the ABI step).
  /-- The initialisation of a structure or union (sub)object by a value
  of its type (C11 6.7.9p13): its bytes are stored, its padding bytes
  taking unspecified values (`PadStore`, 6.2.6.1p6; `Mem.InitAgg`). -/
  | initAggV {bs ws fp b off ty k a stk m c n al m'} : ty.ty = .composite c → ¬ VolIn (L.comps a.unit) ty →
      objSize L.target (L.comps a.unit) (L.enums a.unit) ty.ty = some n → objAlign L.target (L.comps a.unit) (L.enums a.unit) ty.ty = some al →
      PadStore L.target (L.comps a.unit) (L.enums a.unit) ty.ty bs ws → m.InitAgg n al (.blk b off .whole) ws b off m' →
      Step (.expr (.val (.agg bs) fp) (.init b off ty) k a stk m) none (.stmt .null k a stk m')
  /-- An initialiser of a structure or union whose value cannot be stored
  is undefined (the missing value of a call, 6.9.1p12). Of a structure
  or union whose padding layout is unknown, or with a volatile part, only
  the missing value is (used before any store): any other has no store
  rule (`PadStore`, `Step.initAggV`), outside the domain. -/
  | initAggUB {v fp b off ty k a stk m c n al} : ty.ty = .composite c →
      (v = .void ∨ (¬ VolIn (L.comps a.unit) ty ∧ LaidOut L.target (L.comps a.unit) (L.enums a.unit) ty.ty)) →
      objSize L.target (L.comps a.unit) (L.enums a.unit) ty.ty = some n → objAlign L.target (L.comps a.unit) (L.enums a.unit) ty.ty = some al →
      (¬ ∃ bs ws m', v = .agg bs ∧ PadStore L.target (L.comps a.unit) (L.enums a.unit) ty.ty bs ws ∧
        m.InitAgg n al (.blk b off .whole) ws b off m') →
      Step (.expr (.val v fp) (.init b off ty) k a stk m) none .wrong
  /-- A node on structure or union values (`AggNodeIn`) with its operands
  evaluated and no step is undefined (see `Red.loadAgg`, `Red.assignAgg`,
  `Red.memberVal`), as is one with no step once more addresses are
  revealed (`Mem.RevealMore`, as `RedUB.placed`: a member read as a
  `_Bool` from a pointer's bytes). -/
  | exprAggUB {e n ty kids r' e' c k a stk m m₁} : Plug e (.op n ty kids) r' e' → (∀ k ∈ kids, k.done.isSome) →
      AggNodeIn L.target (L.comps a.unit) (L.enums a.unit) n ty kids → Mem.RevealMore m m₁ →
      (¬ ∃ r'' m', Red ⟨L, a⟩ (.op n ty kids) m₁ r'' m') → Step (.expr e c k a stk m) none .wrong
  -- Returns.
  /-- Returning into a caller of the units, from a function whose result
  is not returned in memory (`retInMem`; the others return by
  `retInternalMem`): the value is checked while
  the activation's objects are alive (`Passable`), then they die (a
  pointer to one of them is now dangling, C11 6.2.4p2), and the value
  fills the caller's hole. The call's operands were evaluated before the
  sequence point before the call (6.5.2.2p10), so their accesses are
  settled, by the call (`Footprint.settleCall`: a compound assignment
  using the value comes after the call, `CompoundNoConflict`), and so are
  the first operands of the sequenced operators the call is evaluated
  after (`PlugRet`: `x += (x = 3, f())` is defined). -/
  | retInternal {v k a e c k' a' stk m fp e'} :
      retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = false →
      Passable m v → PlugRet e (.hole fp) (.val v fp.settleCall) e' →
      Step (.ret v k a (.internal e c k' a' :: stk) m) none (.expr e' c k' a' stk (m.freeAll k.scopes))
  /-- **Returning into a caller of the units a result returned in
  memory** (`retInMem` of the function's result type, as
  `CallStep.internalMem` decides; psABI §3.2.3): the value is stored
  into the result object the caller allocated (`Act.resDest`), its
  padding first taking unspecified values as a store gives them
  (`PadStore`, C17 6.2.6.1p6). Nothing is exposed: unlike a return to
  the environment (`Step.retOutMem`), the rule runs no `Mem.ExposeFrags`
  on the stored bytes, so the objects their pointer fragments point to
  keep their exposure and addresses as they were (the return of the
  value, C17 6.8.6.4p3). Then the activation's objects die (6.2.4p2)
  and the caller receives the stored bytes as
  the call's value (`.agg bs'`: the value of a structure does not depend
  on its padding, 6.2.6.1p6), settled as for `retInternal`. The object
  cannot fail the store: it is the caller's fresh block of the result's
  size and alignment, with no declared type, alive until its full
  expression ends (the value must still be of the result's size, and
  `PadStore` must know the type's layout). -/
  | retInternalMem {v k a e c k' a' stk m fp e' p bs bs' n al b off m₁} :
      retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = true → a.resDest = some p → v = .agg bs →
      objSize L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some n →
      objAlign L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some al →
      PadStore L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty bs bs' → m.StoreAgg n al p bs' b off m₁ →
      PlugRet e (.hole fp) (.val (.agg bs') fp.settleCall) e' →
      Step (.ret v k a (.internal e c k' a' :: stk) m) none (.expr e' c k' a' stk (m₁.freeAll k.scopes))
  /-- As `retInternalMem`, for a definition that reached its closing `}`
  without returning a value (`.void`, `Step.nullStop`): nothing is
  stored, and the caller receives the missing value, as `retInternal`
  gives it (a use of it is undefined, C17 6.9.1p12). -/
  | retInternalMemMissing {k a e c k' a' stk m fp e' p} :
      retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = true → a.resDest = some p →
      PlugRet e (.hole fp) (.val .void fp.settleCall) e' →
      Step (.ret .void k a (.internal e c k' a' :: stk) m) none (.expr e' c k' a' stk (m.freeAll k.scopes))
  /-- Returning an indeterminate value, or a pointer to an object whose
  lifetime had already ended, into the units is undefined (explicit
  restriction, as for arguments). -/
  | retIndetUB {v k a e c k' a' stk m} : ¬ Passable m v →
      Step (.ret v k a (.internal e c k' a' :: stk) m) none .wrong
  /-- Returning to the environment: the value becomes an ABI value while
  the activation's objects are alive, then they die, and what the
  environment can reach is shared (the spike's `retTop` and `retOut`).
  The event carries the memory at the return, as bytes (`Mem.SnapOK`:
  every byte of a live shared object is mapped, to its value wherever
  `intByte` defines one; #36's snapshot part). The memory records the
  addresses this return shares, its mask (`Mem.recordRet`, #699), and
  the innermost pending frame's history receives the event with its snapshot
  restricted to them (`Snapshot.restrict`), as the contracts see the
  trace (`Mem.histView`); the trace keeps the full snapshot. The
  snapshot is taken after the shared bytes' fragments are resolved
  (`Mem.RevealShared`, from `m₃` to `m₄`, the memory the environment
  then has; where no resolution of all the shared fragments
  exists, `Step.retOutRefused`). -/
  | retOut {v k a stk m m₁ r m₃ m₄ s} : (∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') → a.resDest = none →
      ToAbiRet L (L.comps a.unit) (L.enums a.unit) m a.fn.type.ret.ty.nonAtomic v m₁ r → (m₁.freeAll k.scopes).ExposeClosure [v] m₃ →
      m₃.RevealShared m₄ → m₄.SnapOK s →
      Step (.ret v k a stk m) (some (.retOut r s)) (.wait (recordEv stk (.retOut r (Snapshot.restrict s m₄.sharedMask))) m₄.recordRet)
  -- The retOut* rules' `Mem.withAddrs` choices carry no `Mem.ShapeAddrs`: no contract is consulted; an unconstrained shape only widens source behaviour.
  /-- The placement refusal of `Step.retOut` (issue #309;
  docs/C-SEMANTICS.md, *Restrictions*, 1): the return's preparation (the
  value's conversion, the sharing and the resolution of the shared
  bytes' fragments) fails at `m`, but its placement-free shape (the
  conversion and the sharing at `m` with some addresses chosen,
  `Mem.withAddrs`; #1132) holds: only a placement is missing. A resource
  limit, not undefined behaviour of C17: a silent step to
  `State.refused`, a fault. A `_Noreturn` function's return is undefined
  in the same state regardless (`Step.retNoreturnUB`), as for the other
  refusals of a return. -/
  | retOutRefused {v k a stk m f m₁ r m₃} : (∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') → a.resDest = none →
      ToAbiRet L (L.comps a.unit) (L.enums a.unit) (m.withAddrs f) a.fn.type.ret.ty.nonAtomic v m₁ r →
      (m₁.freeAll k.scopes).ExposeClosure [v] m₃ →
      (¬ ∃ m₁ r m₃ m₄, ToAbiRet L (L.comps a.unit) (L.enums a.unit) m a.fn.type.ret.ty.nonAtomic v m₁ r ∧
        (m₁.freeAll k.scopes).ExposeClosure [v] m₃ ∧ m₃.RevealShared m₄) → Step (.ret v k a stk m) none .refused
  /-- Returning an indeterminate value to the environment is undefined
  (explicit restriction), whatever its type, as is returning a value with
  no ABI value at any choice of addresses (`Mem.withAddrs`: a fault of
  the value, not of the placement, #1132), where the result type has an
  ABI value (`noAbiTy`, or the value is not passable) and every
  structure or union in it is laid out (`AggsLaidOut`). Returning any
  other `long double` to it, or a structure with no layout here (an
  enumerated member, say), is outside the domain (as for `callUB`). -/
  | retOutUB {v k a stk m} : (∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') → a.resDest = none →
      (noAbiTy L.target a.fn.type.ret.ty = false ∨ ¬ Passable m v) → AggsLaidOut L.target (L.comps a.unit) (L.enums a.unit) [a.fn.type.ret.ty] →
      (¬ ∃ f m₁ r, ToAbiRet L (L.comps a.unit) (L.enums a.unit) (m.withAddrs f) a.fn.type.ret.ty.nonAtomic v m₁ r) →
      Step (.ret v k a stk m) none .wrong
  /-- `retOut`'s sharing closure (`ExposeClosure`) fails at every choice
  of addresses (`Mem.withAddrs`; #1132), where the value converts at
  some: no placement would help (with every block placed, sharing fails
  only where infinitely many blocks are reachable, which no memory the
  units reach has), so undefined, not refused. -/
  | retOutShareUB {v k a stk m} : (∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') → a.resDest = none →
      noAbiTy L.target a.fn.type.ret.ty = false →
      (∃ f m₁ r, ToAbiRet L (L.comps a.unit) (L.enums a.unit) (m.withAddrs f) a.fn.type.ret.ty.nonAtomic v m₁ r) →
      (¬ ∃ f m₁ r m₃, ToAbiRet L (L.comps a.unit) (L.enums a.unit) (m.withAddrs f) a.fn.type.ret.ty.nonAtomic v m₁ r ∧
        (m₁.freeAll k.scopes).ExposeClosure [v] m₃) → Step (.ret v k a stk m) none .wrong
  /-- **Returning to the environment a result returned in memory**
  (psABI §3.2.3; `retInMem`, `InArgs.mem`): the value is stored into the
  result object the call in provided (`Act.resDest`), and the event's
  result is that object's address, an INTEGER value; otherwise as
  `retOut`, whose event this is. Sketch; the premises are normative. For
  the snapshot of a stored pointer fragment whose pointee has died, see
  docs/C-SEMANTICS.md, `c17-143` and `c17-144`; as for `retOut`, the
  snapshot is taken after the shared bytes' fragments are resolved
  (`Mem.RevealShared`, from `m₃` to `m₄`; where no resolution of all
  the shared fragments exists, `Step.retOutMemRefused`). -/
  | retOutMem {v k a stk m p bs bs' n al b off m₁ m₁' m₂ r m₃ m₄ s} : (∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') →
      a.resDest = some p → v = .agg bs →
      objSize L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some n → objAlign L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some al →
      PadStore L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty bs bs' → m.StoreAgg n al p bs' b off m₁ → m₁.ExposeFrags bs' m₁' →
      ToAbi L.target (L.comps a.unit) (L.enums a.unit) m₁' (.pointer a.fn.type.ret) (.ptr p) m₂ r →
      (m₂.freeAll k.scopes).ExposeClosure [v] m₃ → m₃.RevealShared m₄ → m₄.SnapOK s →
      Step (.ret v k a stk m) (some (.retOut (some r) s)) (.wait (recordEv stk (.retOut (some r) (Snapshot.restrict s m₄.sharedMask))) m₄.recordRet)
  /-- The placement refusal of `Step.retOutMem`, as `retOutRefused`:
  after the store, the exposure of the stored bytes' fragments, the
  address's conversion and the sharing hold with some addresses chosen
  (`Mem.withAddrs`; #1132), but those steps and the resolution of the
  shared bytes' fragments do not at the memory itself. -/
  | retOutMemRefused {v k a stk m p bs bs' n al b off m₁ f m₁' m₂ r m₃} : (∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') →
      a.resDest = some p → v = .agg bs →
      objSize L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some n → objAlign L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some al →
      PadStore L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty bs bs' → m.StoreAgg n al p bs' b off m₁ →
      (m₁.withAddrs f).ExposeFrags bs' m₁' →
      ToAbi L.target (L.comps a.unit) (L.enums a.unit) m₁' (.pointer a.fn.type.ret) (.ptr p) m₂ r →
      (m₂.freeAll k.scopes).ExposeClosure [v] m₃ →
      (¬ ∃ m₁' m₂ r m₃ m₄, m₁.ExposeFrags bs' m₁' ∧
        ToAbi L.target (L.comps a.unit) (L.enums a.unit) m₁' (.pointer a.fn.type.ret) (.ptr p) m₂ r ∧
        (m₂.freeAll k.scopes).ExposeClosure [v] m₃ ∧ m₃.RevealShared m₄) →
      Step (.ret v k a stk m) none .refused
  /-- As `retOutMem`, for a definition that reached its closing `}`
  without returning a value (`.void`, `Step.nullStop`): nothing is
  stored, and the environment receives any INTEGER bits, as
  `ToAbiRet.missing` gives, not necessarily the address (an allowance of
  the model). -/
  | retOutMemMissing {k a stk m p w m₃ m₄ s} : (∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') →
      a.resDest = some p → (m.freeAll k.scopes).ExposeClosure [] m₃ → m₃.RevealShared m₄ → m₄.SnapOK s →
      Step (.ret .void k a stk m) (some (.retOut (some (.mk 64 w)) s))
        (.wait (recordEv stk (.retOut (some (.mk 64 w)) (Snapshot.restrict s m₄.sharedMask))) m₄.recordRet)
  /-- The placement refusal of `Step.retOutMemMissing`, as `retOutRefused`:
  the sharing holds with some addresses chosen (`Mem.withAddrs`; #1132),
  but it and the resolution of the shared bytes' fragments do not at the
  memory itself. -/
  | retOutMemMissingRefused {k a stk m p f m₃} : (∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') →
      a.resDest = some p → ((m.withAddrs f).freeAll k.scopes).ExposeClosure [] m₃ →
      (¬ ∃ m₃ m₄, (m.freeAll k.scopes).ExposeClosure [] m₃ ∧ m₃.RevealShared m₄) →
      Step (.ret .void k a stk m) none .refused
  /-- `retOutMemMissing`'s sharing closure fails at every choice of
  addresses (`Mem.withAddrs`), as `retOutShareUB` (#1132). -/
  | retOutMemMissingShareUB {k a stk m p} : (∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') →
      a.resDest = some p → (¬ ∃ f m₃, ((m.withAddrs f).freeAll k.scopes).ExposeClosure [] m₃) →
      Step (.ret .void k a stk m) none .wrong
  /-- `retOutMem`'s exposure of the stored pointer fragments, conversion
  of the address and sharing closure fail at every choice of addresses
  (`Mem.withAddrs`; #1132): a fault of the operands, not of the
  placement, so undefined, as `retOutShareUB`. The exposure fails at a
  fragment of a live pointer past its block's end (`PtrInBlock`), the
  conversion of the result object's address as `ToAbi.ptr` does, and the
  closure where what the value and the environment reach cannot be
  shared at any choice (infinitely many reachable blocks). -/
  | retOutMemShareUB {v k a stk m p bs bs' n al b off m₁} : (∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') →
      a.resDest = some p → v = .agg bs →
      objSize L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some n → objAlign L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some al →
      PadStore L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty bs bs' → m.StoreAgg n al p bs' b off m₁ →
      (¬ ∃ f m₁' m₂ r m₃, (m₁.withAddrs f).ExposeFrags bs' m₁' ∧
        ToAbi L.target (L.comps a.unit) (L.enums a.unit) m₁' (.pointer a.fn.type.ret) (.ptr p) m₂ r ∧
        (m₂.freeAll k.scopes).ExposeClosure [v] m₃) → Step (.ret v k a stk m) none .wrong
  /-- A return with a value whose result object can no longer be stored
  into (the last premise) is the environment's violation: the space is
  the caller's, for the whole call and for the result alone
  (docs/TRUST.md). A return with no value skips this check
  (`retOutMemMissing`). -/
  | retOutMemGone {v k a stk m p n al} : (∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') →
      a.resDest = some p → v ≠ .void →
      objSize L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some n → objAlign L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some al →
      (¬ ∃ b off blk, Mem.Resolve m (m.norm p) n al b off ∧ m.blocks b = some blk ∧ blk.WritableBytes off n) →
      Step (.ret v k a stk m) none .envWrong
  -- The environment.
  /-- The external call at the head of the waiting stack returns, after
  the environment's operations, as its contract allows, leaving no live
  announcement in `[lo, sp)`, from the innermost call in progress's `lo`
  to the call out's witness `sp`, when the trace has such a call
  (`RetBreach`). The call's operands are settled,
  by the call, with the first operands of the sequenced operators it is
  evaluated after (`PlugRet`), as for `retInternal`. After the return
  the environment may no longer write the call's result buffer, if it
  has one (`Mem.endEnvWrite`, `Block.envNoWrite`), which it may still
  read while the buffer is live (until `Step.tmpsEnd`, or the caller's
  return where a jump abandons the full expression). -/
  | extRet {f args hist rt e c k a stk m r ops m₁ m₂ v fp e'} :
      (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log)) args (Event.eraseLog hist) m.lastView m.sharedView (.extRet r ops) → m.EnvOps (E.area log) ops m₁ →
      ExtRetVal L m₁ a rt r m₂ v → PlugRet e (.hole fp) (.val v fp.settleCall) e' →
      ¬ RetBreach log m₁ →
      Step (.wait (.pending f args hist rt e c k a :: stk) m) (some (.extRet r ops))
        (.expr e' c k { a with outDest := none } stk (m₂.endEnvWrite a.outDest).popView)
  /-- The environment calls a function shared with it, at the top level
  or as a callback during an external call or an `asm` block (one with
  `asmMemory`, `asmRespOK`), as `ContractOK` allows. The definition is in the ABI
  relation's domain (`DefCovered`): a call in to one that is not is the
  environment's violation (`EnvViolation`, `Event.callInUncovered`). The
  event's layout witness `lo` and `top` (the stack's low end and the
  call's stack top, `Event.callIn`) is the environment's choice, any
  here: the ABI relation fixes it to the machine's (`Abi.AbiMatch`). No
  live announcement may meet the stack below `top` from `lo` after the
  operations (`Mem.EnvMeets`): the callee's frames go there. -/
  | callIn {stk m f args ops lo top u d body m₁ m₂ vs dest a' m₃ bs} : ContractOK L E log m₁ stk (.callIn f args ops lo top) →
      CallInTarget L m₁ f u d body → DefCovered L.target (L.comps u) (L.enums u) d.type body = true →
      m.EnvOps (E.area log) ops m₁ →
      InArgs L m₁ u d body args m₂ vs dest →
      hasVolParam body = false → BindParams L (Act.startIn u d body dest) m₂ body.params.toList vs a' m₃ bs →
      ¬ m₁.EnvMeets lo top →
      Step (.wait stk m) (some (.callIn f args ops lo top))
        (.stmt body.body (.endBlock bs .stop) a' (recordEv stk (.callIn f args ops lo top)) m₃)
  /-- A callback into a function with volatile parameters, which first
  writes them (`volEntry`, as `CallStep.internalVol`). -/
  | callInVol {stk m f args ops lo top u d body m₁ m₂ vs dest a' m₃ bs} : ContractOK L E log m₁ stk (.callIn f args ops lo top) →
      CallInTarget L m₁ f u d body → DefCovered L.target (L.comps u) (L.enums u) d.type body = true →
      m.EnvOps (E.area log) ops m₁ →
      InArgs L m₁ u d body args m₂ vs dest →
      hasVolParam body = true → BindParams L (Act.startIn u d body dest) m₂ body.params.toList vs a' m₃ bs →
      ¬ m₁.EnvMeets lo top →
      Step (.wait stk m) (some (.callIn f args ops lo top))
        (.stmt (volEntry body) (.endBlock bs .stop) a' (recordEv stk (.callIn f args ops lo top)) m₃)
  /-- A callback whose parameters cannot be placed (explicit restriction).
  The definition is covered (`DefCovered`), so no parameter is one that no
  rule binds: a structure or union (`AggsLaidOut`, `VolAggParams`) or an
  enumerated type without a chunk (`EnumParams`); a call in to such a definition is
  `callInUncovered`. The callback was made: its event, with the environment's operations
  before it, is in the trace before the undefined behaviour (PLAN.md,
  *The correctness theorems*: the target may deviate only after a trace
  prefix that a source execution reaching undefined behaviour has). -/
  | callInUB {stk m f args ops lo top u d body m₁ m₂ vs dest} : ContractOK L E log m₁ stk (.callIn f args ops lo top) →
      CallInTarget L m₁ f u d body → DefCovered L.target (L.comps u) (L.enums u) d.type body = true →
      m.EnvOps (E.area log) ops m₁ →
      InArgs L m₁ u d body args m₂ vs dest →
      (¬ ∃ a' m₃ bs, BindParams L (Act.startIn u d body dest) m₂ body.params.toList vs a' m₃ bs) →
      ¬ m₁.EnvMeets lo top →
      Step (.wait stk m) (some (.callIn f args ops lo top)) .wrong
  /-- The environment terminates the process (`exit`, `abort`), after its
  operations, as the contract of the innermost pending external call or
  `asm` block (for a block, also its permissions, `asmRespOK`) or, with
  nothing pending, the top-level caller's allows (`ContractOK`). -/
  | exit {stk m s ops m₁} : ContractOK L E log m stk (.exit s ops) → m.EnvOps (E.area log) ops m₁ →
      Step (.wait stk m) (some (.exit s ops)) .halted
  | abort {stk m ops m₁} : ContractOK L E log m stk (.abort ops) → m.EnvOps (E.area log) ops m₁ →
      Step (.wait stk m) (some (.abort ops)) .halted
  /-- During an external call at the head of the waiting stack (for an
  `asm` block, `asmIdle`), the environment may compute without
  interacting, for a while or for ever (so a call that never returns
  diverges), whatever the contract of the call says: computing for a
  while before a response is never a violation, and computing for ever
  where the contract forbids it (`Contract.diverge` false: `exit` must
  terminate, `putchar` must return) is a violation only of the infinite
  execution, whose behaviour is then the silent divergence `Beh.diverge`,
  which only a target that diverges silently after the same trace
  matches (docs/C-SEMANTICS.md, *The environment*). A finite step to
  `envWrong` here would let the source excuse any target continuation
  after the call, even one in which the environment returns at once
  (PR 21's second review). -/
  | envIdle {f args hist rt e c k a stk m} :
      Step (.wait (.pending f args hist rt e c k a :: stk) m) none (.wait (.pending f args hist rt e c k a :: stk) m)
  /-- During an external call at the head of the waiting stack (for an
  `asm` block, `asmStep`), the environment makes operations (on
  memory, and observable I/O) and keeps control, as the contract of the
  call allows: the call stays pending, so a function that writes a byte
  and then computes for ever has the byte in its trace before it
  diverges (`envIdle`). -/
  | envStep {f args hist rt e c k a stk m ops m₁} : (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log)) args (Event.eraseLog hist) m.lastView m.sharedView (.envStep ops) →
      m.EnvOps (E.area log) ops m₁ →
      Step (.wait (.pending f args hist rt e c k a :: stk) m) (some (.envStep ops))
        (.wait (.pending f args (hist ++ [.envStep ops]) rt e c k a :: stk) m₁)
  /-- The environment broke its contract. -/
  | envBad {stk m ev} : EnvViolation L E log stk m ev → Step (.wait stk m) (some ev) .envWrong
  /-- The resource fallback of an environment response (explicit
  restriction: docs/C-SEMANTICS.md, *Restrictions*, 1 (b); issue #309):
  see the premises and `envRespOps`. The placement failure is judged on
  the memory as it is (`Mem.EnvPlaceFail`, with the marks of returned
  call outs' result buffers), and that no execution completes with those
  marks erased (`Mem.eraseEnvMarks`): a response that completes but for a
  write of such a buffer is not this fallback; the write is not
  permitted (`Mem.EnvBadOps`), so the response is the environment's
  violation (`envBad`) wherever `EnvViolation` classifies its event so. -/
  | envPlaceUB {stk m ev ops} : envRespOps ev = some ops → ContractOK L E log m stk ev → EnvRespOK L stk m ev →
      m.EnvPlaceFail (E.area log) ops → (¬ ∃ m₁, m.eraseEnvMarks.EnvOps (E.area log) ops m₁) →
      Step (.wait stk m) (some ev) .wrong
  -- Statement expressions (GNU; docs/C-SEMANTICS.md, *Statement expressions*).
  /-- A statement expression `({ ... })` at an evaluable position (GCC's
  manual, *Statement Exprs*): as with a function call, its evaluation is
  not interleaved with the rest of the enclosing expression, which waits
  with a hole for its value (`Cont.stmtExpr`), as `CallStep` makes it
  wait for a call's. Its objects are allocated on entry, as a block's
  are (`AllocLocals`, C17 6.2.4p6), and its statements run in order in
  the same activation, so a `return`, `break`, `continue` or `goto` in
  them may leave it (the enclosing expression is then abandoned, and the
  statement expression's objects end with the blocks the jump leaves,
  `Cont.scopes`, `Cont.breakOut`, `Cont.continueAt`). Like a call, it
  does not start while a read-modify-write is in progress
  (`RExpr.rmwOpen`, `Step.call`). -/
  | stmtExprS {e xs body v ty cat loc e' c k a stk m a' m' bs} : ¬ ExprConflict e →
      Plug e (.src (.mk (.stmtExpr xs body v) ty cat loc)) (.hole []) e' → AllocLocals L a m xs.toList a' m' bs →
      e.rmwOpen = false →
      Step (.expr e c k a stk m) none (.stmt .null (.seq body.toList (.stmtExpr bs v body.toList e' c k)) a' stk m')
  /-- A statement expression whose objects cannot be placed (explicit
  restriction, as `blockUB`). As its start, this waits for a
  read-modify-write in progress (`RExpr.rmwOpen`, `stmtExprS`). -/
  | stmtExprUB {e xs body v ty cat loc e' c k a stk m} : ¬ ExprConflict e →
      Plug e (.src (.mk (.stmtExpr xs body v) ty cat loc)) (.hole []) e' →
      (∀ x ∈ xs.toList, ∃ lv, a.localVar x = some lv ∧ (objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty).isSome) →
      (¬ ∃ a' m' bs, AllocLocals L a m xs.toList a' m' bs) → e.rmwOpen = false → Step (.expr e c k a stk m) none .wrong
  /-- After its statements, the value of a statement expression, its last
  expression statement, is evaluated, a full expression (6.8p4), while
  its objects are alive. -/
  | stmtExprEnd {bs v body e c k a stk m} :
      Step (.stmt .null (.stmtExpr bs (some v) body e c k) a stk m) none
        (.expr (.src v) .stmtVal (.stmtExpr bs (some v) body e c k) a stk m)
  /-- The value fills the hole of the enclosing expression, after the
  statement expression's objects end. Its accesses are in no footprint of
  the enclosing expression: they were made in full expressions of their
  own, not interleaved with the rest of it. -/
  | stmtExprVal {v fp bs ov body e c k a stk m e'} : Plug e (.hole []) (.val v []) e' →
      Step (.expr (.val v fp) .stmtVal (.stmtExpr bs ov body e c k) a stk m) none (.expr e' c k a stk (m.freeAll bs))
  /-- An lvalue result designates its object. The pinned frontend gives
  none (lean-c-frontend#392): a statement expression is always an rvalue,
  and one GCC 14 folds to an lvalue is that lvalue, with no `stmtExpr`
  node; the rule is for ASTs that have one. An object of
  the statement expression itself (`({ (int){42}; })`, whose literal is
  one of them) ends with it, so its lvalue cannot be read after: that
  result is outside the domain (stuck). The designated object is that of the
  pointer as earlier accesses have resolved it (`Mem.norm`); one still
  ambiguous between a block of the statement expression and another is
  stuck too. So is a volatile lvalue result, `({ v; })` with `v` a
  `volatile int`, which GCC does not give (it rejects `({ v; }) = 42`). -/
  | stmtExprLoc {p fp bs ov body e c k a stk m e'} : Plug e (.hole []) (.loc p []) e' →
      (∀ b ∈ bs, ∀ off s, m.norm p ≠ .blk b off s) →
      (∀ b ∈ bs, ∀ b' i s, m.norm p ≠ .amb b b' i s ∧ m.norm p ≠ .amb b' b i s) →
      (∀ v, ov = some v → v.ty.quals.volatile = false) →
      Step (.expr (.loc p fp) .stmtVal (.stmtExpr bs ov body e c k) a stk m) none (.expr e' c k a stk (m.freeAll bs))
  /-- A statement expression with no value (`none`: the frontend gives
  none when the last item of its body that is not a null statement, a
  pragma or a static assertion is not an expression statement) has type
  `void` (GCC's manual): its value is `.void`, which
  a use that accepts a `void` operand takes (a cast to `void`, the left
  operand of a comma, an expression statement) or passes on (`Red.valR`:
  the right operand of a comma, 6.5.17p2, and the arms of a conditional,
  both `void`, 6.5.15p3). -/
  | stmtExprVoid {bs body e c k a stk m e'} : Plug e (.hole []) (.val .void []) e' →
      Step (.stmt .null (.stmtExpr bs none body e c k) a stk m) none (.expr e' c k a stk (m.freeAll bs))
  /-- `goto l` from inside statement expressions to the label `l` in the
  statements of one of them (`Cont.seekIn`), first leaving the blocks
  inside it that do not enclose the label, as `gotoLeave`. -/
  | gotoInLeave {l k a stk m fs t f k₁ rest} : k.seekIn l = some (fs, t, f) → keptPart a k.scopes fs f = (k₁, rest) →
      (∃ b ∈ k.scopes, b ∉ k₁.scopes) →
      Step (.stmt (.goto l) k a stk m) none (.stmt (.goto l) k₁ a stk (m.freeAll (k.scopes.filter (· ∉ k₁.scopes))))
  /-- Such a `goto` that leaves no block enters the rest of the path, as
  `gotoS`. -/
  | gotoInS {l k a stk m fs t f k₁ rest a' m' k'} : k.seekIn l = some (fs, t, f) →
      keptPart a k.scopes fs f = (k₁, rest) → (∀ b ∈ k.scopes, b ∈ k₁.scopes) →
      Enter L a m rest k₁ a' m' k' → Step (.stmt (.goto l) k a stk m) none (.stmt t k' a' stk m')
  /-- Such a `goto` into blocks whose objects cannot be placed (explicit
  restriction, as `gotoUB`). -/
  | gotoInUB {l k a stk m fs t f k₁ rest} : k.seekIn l = some (fs, t, f) →
      keptPart a k.scopes fs f = (k₁, rest) → (∀ b ∈ k.scopes, b ∈ k₁.scopes) → PathSized L a rest →
      (¬ ∃ a' m' k', Enter L a m rest k₁ a' m' k') → Step (.stmt (.goto l) k a stk m) none .wrong
  -- GNU inline assembly (docs/C-SEMANTICS.md, *Inline assembly*).
  /-- An `asm` statement with operands starts by evaluating one of them,
  any one (the operands are unsequenced with respect to each other,
  lean-c-frontend `docs/AST.md`, *Sequencing*): an output's lvalue, an
  input's lvalue (a memory operand) or rvalue. -/
  | asmS {info outs ins k a stk m j e} : (outs.toList ++ ins.toList)[j]? = some e →
      Step (.stmt (.asm info outs ins) k a stk m) none
        (.expr (.src e) (.asmOp info outs ins (List.replicate (outs.size + ins.size) none) j) k a stk m)
  /-- An operand is evaluated; another one, any of those left, is next. No
  sequence point separates them: the footprints are kept, and an operand
  whose accesses conflict with an earlier one's goes no further
  (`Step.asmConflictUB`). -/
  | asmNext {r fp info outs ins res i k a stk m j e} : r.done = some fp →
      (∀ (j' : Nat) (r' : RExpr), res[j']? = some (some r') → ¬ Conflict r.touched r'.touched) →
      (res.set i (some r))[j]? = some none → (outs.toList ++ ins.toList)[j]? = some e →
      Step (.expr r (.asmOp info outs ins res i) k a stk m) none
        (.expr (.src e) (.asmOp info outs ins (res.set i (some r)) j) k a stk m)
  /-- Every operand evaluated, the block starts (GCC manual, *Extended
  Asm*; lean-c-frontend `docs/AST.md`, *Sequencing*: the assembly is
  sequenced after the operands' evaluation; see the premises; C11 6.5p2
  for the accesses; for the outputs' old values, see `asmKill`). -/
  | asmEnter {r fp info outs ins res i k a stk m rs m₀ m₁ args vals regs ds xs ws roots m₂} : r.done = some fp →
      res.set i (some r) = rs.map some →
      AsmItemsOK L.target (L.comps a.unit) (L.enums a.unit) (asmItems info outs ins rs) → Mem.RevealMore m m₀ → m₀.AllPlaced →
      AsmArgs L.target (L.comps a.unit) (L.enums a.unit) m₀ (asmItems info outs ins rs) m₁ args vals regs ds xs ws roots →
      NoConflict (asmFootprints (asmItems info outs ins rs) xs) → AsmDisjoint ws →
      AsmShare (asmMemory info) roots (asmKill regs m₁) m₂ → (E.asm info).pre (Event.eraseLog (m₂.histView log)) vals m₂.envView →
      Step (.expr r (.asmOp info outs ins res i) k a stk m) (some (.asm info args))
        (.wait (.asm info args [] regs ds k a :: recordEv stk (.asm info args)) m₂.pushView)
  /-- An `asm` statement without operands (a basic `asm`, or an extended
  one with none) starts at once, in a complete placement, as
  `asmEnter`. -/
  | asmS0 {info outs ins k a stk m m₀ m₂} : outs.size + ins.size = 0 → Mem.RevealMore m m₀ →
      m₀.AllPlaced → AsmShare (asmMemory info) [] m₀ m₂ →
      (E.asm info).pre (Event.eraseLog (m₂.histView log)) [] m₂.envView →
      Step (.stmt (.asm info outs ins) k a stk m) (some (.asm info []))
        (.wait (.asm info [] [] [] [] k a :: recordEv stk (.asm info [])) m₂.pushView)
  /-- Two operands have made conflicting accesses (C11 6.5p2): the one
  being evaluated and one evaluated before. -/
  | asmConflictUB {e info outs ins res i k a stk m} {j : Nat} {r' : RExpr} : res[j]? = some (some r') →
      Conflict e.touched r'.touched → Step (.expr e (.asmOp info outs ins res i) k a stk m) none .wrong
  /-- As `asmConflictUB`, in an operand holding a call returned in memory,
  under its temporaries (`ExprCont.tmps`, `ExprCont.asmConflict`): the
  conflict is the same before the operand's evaluation ends. -/
  | asmConflictTmpsUB {e bs c k a stk m} : (ExprCont.tmps bs c).asmConflict e.touched →
      Step (.expr e (.tmps bs c) k a stk m) none .wrong
  /-- A volatile read-modify-write in an operand whose read conflicts
  with the accesses of an operand evaluated before (C11 6.5p2, applied to
  the operands as by `asmConflictUB`: `asm ("" :: "r"(v = 4), "r"(v++))`
  once the assignment is made) is undefined once the read is made, after
  the read's event and without the write (`ExprCont.asmConflict`; and
  `volRMW` does not make it), as `volRMWReadConflictUB` is within one
  expression. -/
  | asmVolRMWConflictUB {e r r' e' info outs ins res i k a stk m m' evs eR} :
      ¬ ExprConflict e → Plug2 e r r' e' (rmwAfterRead r') eR → VolRMW L.target (L.enums a.unit) (L.prog a.unit) r m evs r' m' →
      (ExprCont.asmOp info outs ins res i).asmConflict eR.touched →
      Step (.expr e (.asmOp info outs ins res i) k a stk m) none (.emit (evs.take 1) .wrong)
  /-- As `asmVolRMWConflictUB`, in an operand holding a call returned in
  memory, under its temporaries (`ExprCont.tmps`). -/
  | asmVolRMWConflictTmpsUB {e r r' e' bs c k a stk m m' evs eR} :
      ¬ ExprConflict e → Plug2 e r r' e' (rmwAfterRead r') eR → VolRMW L.target (L.enums a.unit) (L.prog a.unit) r m evs r' m' →
      (ExprCont.tmps bs c).asmConflict eR.touched →
      Step (.expr e (.tmps bs c) k a stk m) none (.emit (evs.take 1) .wrong)
  /-- See the premises, `AsmArgs`, `asmStoreUB` and `asmPlaceUB` (C11
  6.3.2.1p1, 6.5.3.2p4, 6.2.4p2, 6.7.3p6, 6.5p2; restriction 2). -/
  | asmUB {r fp info outs ins res i k a stk m rs m₀} : r.done = some fp → res.set i (some r) = rs.map some →
      AsmItemsOK L.target (L.comps a.unit) (L.enums a.unit) (asmItems info outs ins rs) → Mem.RevealMore m m₀ → m₀.AllPlaced →
      AsmOutsDisjoint L.target (L.enums a.unit) m₀ (asmItems info outs ins rs) →
      (¬ ∃ m₁ args vals regs ds xs ws roots m₂,
        AsmArgs L.target (L.comps a.unit) (L.enums a.unit) m₀ (asmItems info outs ins rs) m₁ args vals regs ds xs ws roots ∧
        NoConflict (asmFootprints (asmItems info outs ins rs) xs) ∧ AsmShare (asmMemory info) roots (asmKill regs m₁) m₂ ∧
        (E.asm info).pre (Event.eraseLog (m₂.histView log)) vals m₂.envView) →
      Step (.expr r (.asmOp info outs ins res i) k a stk m) none .wrong
  /-- A block without operands whose precondition fails, after the
  address of every block, live or dead, is fixed (`Mem.RevealMore`,
  `Mem.AllPlaced`, as for `asmUB`). -/
  | asmS0UB {info outs ins k a stk m m₀} : outs.size + ins.size = 0 → Mem.RevealMore m m₀ →
      m₀.AllPlaced → (¬ ∃ m₂, AsmShare (asmMemory info) [] m₀ m₂ ∧ (E.asm info).pre (Event.eraseLog (m₂.histView log)) [] m₂.envView) →
      Step (.stmt (.asm info outs ins) k a stk m) none .wrong
  /-- The resource fallback of an `asm` block's start (`asmEnter`; see
  `Mem.AllPlaced`; explicit restriction: docs/C-SEMANTICS.md,
  *Restrictions*, 1 (b); issue #309). -/
  | asmPlaceUB {r fp info outs ins res i k a stk m} {rs : List RExpr} : r.done = some fp →
      res.set i (some r) = rs.map some → AsmItemsOK L.target (L.comps a.unit) (L.enums a.unit) (asmItems info outs ins rs) →
      AsmOutsApart L.target (L.enums a.unit) m (asmItems info outs ins rs) →
      (¬ ∃ m₀, Mem.RevealMore m m₀ ∧ m₀.AllPlaced) →
      Step (.expr r (.asmOp info outs ins res i) k a stk m) none .wrong
  /-- The resource fallback of `asmS0`. -/
  | asmS0PlaceUB {info outs ins k a stk m} : outs.size + ins.size = 0 →
      (¬ ∃ m₀, Mem.RevealMore m m₀ ∧ m₀.AllPlaced) →
      Step (.stmt (.asm info outs ins) k a stk m) none .wrong
  /-- The block ends, after its operations, within its memory
  permissions (`Mem.AsmOps`), as its contract allows, falling through:
  its register outputs' values are read with their types (`OfAbiList`)
  and stored (`AsmStores`, sequenced after the block), and the statement
  after the `asm` runs. The event is recorded for the innermost pending
  external call or `asm` block below, if any (`recordEv`). -/
  | asmRet {info ins hist rs ds k a stk m outs ops m₁ m₂ vs m₃} :
      (E.asm info).allowed (Event.eraseLog (m.histView log)) ins (Event.eraseLog hist) (.asmRet outs ops none) → m.AsmOps (E.area log) (asmMemory info) rs ops m₁ →
      OfAbiList L.target (L.comps a.unit) (L.enums a.unit) m₁ (ds.map (·.2.ty)) outs m₂ vs → AsmStores L.target (L.enums a.unit) m₂ ds vs m₃ →
      Step (.wait (.asm info ins hist rs ds k a :: stk) m) (some (.asmRet outs ops none))
        (.stmt .null k a (recordEv stk (.asmRet outs ops none)) m₃.popView)
  /-- A register output cannot be stored after the block (its object
  died during it: a `"memory"` block freed it, C11 6.2.4p2; or it may not
  be modified: a `const` object, 6.7.3p6): undefined, after the block's
  end. -/
  | asmStoreUB {info ins hist rs ds k a stk m outs ops m₁ m₂ vs} :
      (E.asm info).allowed (Event.eraseLog (m.histView log)) ins (Event.eraseLog hist) (.asmRet outs ops none) → m.AsmOps (E.area log) (asmMemory info) rs ops m₁ →
      OfAbiList L.target (L.comps a.unit) (L.enums a.unit) m₁ (ds.map (·.2.ty)) outs m₂ vs → (¬ ∃ m₃, AsmStores L.target (L.enums a.unit) m₂ ds vs m₃) →
      Step (.wait (.asm info ins hist rs ds k a :: stk) m) (some (.asmRet outs ops none)) .wrong
  /-- During the block, the environment makes operations within the
  block's permissions and keeps control, as the contract allows. -/
  | asmStep {info ins hist rs ds k a stk m ops m₁} : (E.asm info).allowed (Event.eraseLog (m.histView log)) ins (Event.eraseLog hist) (.asmStep ops) →
      m.AsmOps (E.area log) (asmMemory info) rs ops m₁ →
      Step (.wait (.asm info ins hist rs ds k a :: stk) m) (some (.asmStep ops))
        (.wait (.asm info ins (hist ++ [.asmStep ops]) rs ds k a :: stk) m₁)
  /-- The block computes without interacting, for a while or for ever,
  as `envIdle` (`AsmContract.diverge` is not checked). -/
  | asmIdle {info ins hist rs ds k a stk m} :
      Step (.wait (.asm info ins hist rs ds k a :: stk) m) none (.wait (.asm info ins hist rs ds k a :: stk) m)
  /-- The block traps (`ud2`): the process ends abnormally, as at
  `__builtin_trap()` (`Step.trap`), which `Beh.trap` observes, as the
  contract allows (`AsmContract.trap`). A trap it rules out is no
  behaviour of the source: the assembled block behaving as its contract
  says is a premise of correctness, as for every response (a silent
  violation would excuse the rest of an execution in which the block did
  not trap). -/
  | asmTrap {info ins hist rs ds k a stk m} : (E.asm info).trap (Event.eraseLog (m.histView log)) ins (Event.eraseLog hist) →
      Step (.wait (.asm info ins hist rs ds k a :: stk) m) none .trapped
  /-- The environment broke the contract or the permissions of a block. -/
  | asmBad {stk m ev} : AsmViolation L E log stk m ev → Step (.wait stk m) (some ev) .envWrong
  -- Multi-event steps (docs/C-SEMANTICS.md, *Multi-event steps*).
  /-- The next of the pending events of a step (`State.emit`). -/
  | emitCons {ev evs s} : Step (.emit (ev :: evs) s) (some ev) (.emit evs s)
  /-- Once they are all in the trace, the state the step reached. -/
  | emitNil {s} : Step (.emit [] s) none s
  -- Volatile read-modify-write (`VolRMW.lean`).
  /-- A volatile compound assignment or `++`/`--` (`VolRMW`), at any
  evaluable position: its read's and write's events, pending
  (`State.emit`), recorded in that order for the contract of the
  innermost pending external call or `asm` block, if any (`recordEv`, as
  `Step.vol`). Its read conflicts with no
  unsequenced access (`rmwAfterRead`: the expression after the read
  alone, at the same position, `Plug2`, has no conflict, nor with an
  `asm` operand evaluated before, `ExprCont.asmConflict`). -/
  | volRMW {e r r' e' c k a stk m m' evs eR} : ¬ ExprConflict e → Plug2 e r r' e' (rmwAfterRead r') eR →
      VolRMW L.target (L.enums a.unit) (L.prog a.unit) r m evs r' m' → ¬ ExprConflict eR → ¬ c.asmConflict eR.touched →
      Step (.expr e c k a stk m) none (.emit evs (.expr e' c k a (evs.foldl recordEv stk) m'))
  /-- One whose read conflicts with an unsequenced access (C11 6.5p2: in
  `(v = 4) + v++`, once the assignment is made) is undefined once the
  read is made, as an access is once it conflicts (`exprConflictUB`):
  after the read's event, without the write. -/
  | volRMWReadConflictUB {e r r' e' c k a stk m m' evs eR} : ¬ ExprConflict e →
      Plug2 e r r' e' (rmwAfterRead r') eR → VolRMW L.target (L.enums a.unit) (L.prog a.unit) r m evs r' m' → ExprConflict eR →
      Step (.expr e c k a stk m) none (.emit (evs.take 1) .wrong)
  /-- One with no step, also once more addresses are revealed or the
  byte it reads as a character is picked (`RevealPick`, as
  `Step.volUB`), is undefined, after the read's
  event if the read can be made (`VolRMWReadEvs`: the undefined part
  comes after it, as in `v += INT_MAX` with `v` holding 1). As for the
  other redexes, not once a conflict is there (`exprConflictUB`). -/
  | volRMWUB {e r r' e' c k a stk m m₁ evs} : ¬ ExprConflict e → Plug e r r' e' → VolRMWRedex L.target (L.enums a.unit) r → RevealPick L.target (L.enums a.unit) r m m₁ →
      VolRMWReadEvs L.target (L.enums a.unit) r m₁ evs → (¬ ∃ evs' r'' m', VolRMW L.target (L.enums a.unit) (L.prog a.unit) r m₁ evs' r'' m') →
      Step (.expr e c k a stk m) none (.emit evs .wrong)
  -- Small constructs (docs/C-SEMANTICS.md, *Small constructs*).
  /-- A declaration without an initialiser (`init x #[]`, lean-c-frontend
  `docs/AST.md`, `Stmt.init`) makes its object's value indeterminate each
  time it is reached (C17 6.8p3, 6.7.9p10), also when a backward `goto`
  reaches it again without leaving the object's block (6.2.4p6: the object
  keeps its storage and lifetime): every byte becomes indeterminate. The
  alternative `initS` leaves the bytes as they are, which is one of the
  values an indeterminate object may have (3.19.2, an unspecified value),
  and for a structure or union `initAgg` zeroes them, another.
  Both alternatives are executions of the program: where reading the
  reset bytes is undefined, the execution through this rule is; where it
  is not, the two may differ, e.g. the environment reading a byte of a
  shared object may see any byte after the reset (`Mem.ReadOK`) and only
  the old one without it. A
  declaration of a scalar with an initialiser never resets its object
  (6.8p3: only the initialiser is evaluated and stored; `int x = again ?
  x + 1 : 10;` reads `x`'s current value). One of a structure or union is
  zeroed before its stores (`initAgg`), so `struct S s = { again ? s.n +
  1 : 10 };` reached again reads 0 (docs/C-SEMANTICS.md, *Known
  imprecisions*). -/
  | initIndet {x k a stk m b lv n blk} : a.locals x = some b → a.localVar x = some lv →
      objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some n → m.blocks b = some blk → blk.alive → n ≤ blk.size →
      Step (.stmt (.init x #[]) k a stk m) none
        (.stmt .null k a stk (m.update b (Mem.setBytes blk 0 (List.replicate n .undef))))
  /-- The initialisation of a non-volatile `nullptr_t` (subobject of an)
  automatic object with `nullptr` (C23 6.7.10): it holds the
  representation of a null pointer (C23 7.21.2), stored as `initV` stores
  a pointer. (A `nullptr_t` object has no access chunk, so `initV` does
  not apply; the subobject of an automatic object is always in bounds and
  aligned, so this has a step.) -/
  | initNullptr {v fp b off ty k a stk m m'} : ty.ty = .nullptr → ty.quals.volatile = false → NullVal v →
      m.Initialise .ptr L.target.pointer.align (.blk b off .whole) (.ptr (.addr 0)) b off m' →
      Step (.expr (.val v fp) (.init b off ty) k a stk m) none (.stmt .null k a stk m')
  /-- An initialiser of a `nullptr_t` (subobject of an) automatic object
  whose value is not `nullptr`: the missing value of a call that reached
  the `}` of a function returning `nullptr_t` (6.9.1p12), undefined. -/
  | initNullptrUB {v fp b off ty k a stk m} : ty.ty = .nullptr → ty.quals.volatile = false → ¬ NullVal v →
      Step (.expr (.val v fp) (.init b off ty) k a stk m) none .wrong
  /-- A `#pragma` (or `_Pragma`) among the statements does nothing when
  reached (C11 6.10.6: a pragma's effect is implementation-defined; the
  frontend gives each pragma it gives a meaning to its effect in the
  program already, lean-c-frontend `docs/AST.md`, `Stmt.pragma`; GCC's
  loop pragmas are optimisation hints). The standard pragmas of the
  floating-point environment are not among them (`pragmaNoop`): a body
  reaching one is stuck, outside the semantics' domain. (`FENV_ACCESS`
  has lexical scope, C11 7.6.1p2: the operations in it, which the
  frontend flags, are evaluated in the default environment however they
  are reached; docs/C-SEMANTICS.md, *Known imprecisions*.) -/
  | pragmaS {d k a stk m} : pragmaNoop d = true → Step (.stmt (.pragma d) k a stk m) none (.stmt .null k a stk m)
  /-- A function declared `_Noreturn` (or with GCC's `noreturn` attribute,
  or C23's `[[noreturn]]`; `Linked.NoreturnFn`, any declaration of it in
  the link) shall not return to its caller (C11 6.7.4p8), so a
  return from it is undefined (C11 4p2: a "shall" outside a constraint).
  The return rules (`retInternal`, `retOut`, `retOutMem`,
  `retOutMemMissing` and their fallbacks) also apply; an undefined
  execution among them makes the return undefined. -/
  | retNoreturnUB {v k a stk m} : L.NoreturnFn a.fn → Step (.ret v k a stk m) none .wrong
  /-- An external function declared `_Noreturn` in a unit of the link
  (C11 6.7.4p8, as for `retNoreturnUB`; the declaration names the
  function the environment defines, 6.2.2p2) shall not return either: a
  return that `extRet` would take (its contract allows it, its
  operations are valid on memory and its result reads as `ExtRetVal`
  reads it, and after its operations no live announcement meets
  `[lo, sp)` when the innermost call `activeCalls` records waits on
  that call out, `RetBreach`; `extRet` also applies) is undefined after its event.
  Which bad responses are the environment's violation (`envBad`), not
  the program's undefined behaviour, is `EnvViolation`'s to say: a
  return of the wrong shape (`RetShape`) is impossible, and neither. -/
  | extRetNoreturnUB {f args hist rt e c k a stk m r ops m₁ m₂ v} :
      (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log)) args (Event.eraseLog hist) m.lastView m.sharedView (.extRet r ops) → m.EnvOps (E.area log) ops m₁ → ExtRetVal L m₁ a rt r m₂ v →
      (∃ d ∈ L.funDecls ⟨none, f⟩, d.2.noreturn = true) → ¬ RetBreach log m₁ →
      Step (.wait (.pending f args hist rt e c k a :: stk) m) (some (.extRet r ops)) .wrong
  -- Milestone 4, volatile.
  /-- A read-write register output of an `asm` statement through a
  non-volatile lvalue that touches an object defined `volatile`
  (`"+r"(*(int *)&v)` for `volatile int v`). The semantics reads it
  before the block (`AsmArgs.outRW`), so the program accesses the object
  through a non-volatile lvalue (C17 6.7.3p7 (N1570's p6)). For a write-only one, see
  `asmRetVolUB`. -/
  | asmVolUB {r fp info outs ins res i k a stk m m₀ rs e p fq c al b off blk} {j : Nat} {it : AsmItem} : r.done = some fp →
      res.set i (some r) = rs.map some → outs[j]? = some e → (asmItems info outs ins rs)[j]? = some it →
      it.regOut L.target (L.enums a.unit) = true → it.rw = true → it.res = .loc p fq → it.ty.quals.volatile = false →
      accessOf L.target (L.enums a.unit) it.ty = some (c, al) → m₀.Resolve (m₀.norm p) c.size al b off → m₀.blocks b = some blk →
      VolTouch ⟨L, a⟩ (some e) blk off c.size (fun _ => 255) → AsmOutsDisjoint L.target (L.enums a.unit) m₀ (asmItems info outs ins rs) →
      AsmItemsOK L.target (L.comps a.unit) (L.enums a.unit) (asmItems info outs ins rs) → Mem.RevealMore m m₀ → m₀.AllPlaced →
      Step (.expr r (.asmOp info outs ins res i) k a stk m) none .wrong
  /-- The block ends as `asmRet` would end it, and a register output's
  store after it (`AsmStores`, of a non-volatile type: `AsmItemsOK`)
  touches an object defined `volatile`: `"=r"(*(int *)&v)` for `volatile
  int v` stores through a non-volatile lvalue (C17 6.7.3p7 (N1570's p6)), undefined
  after the block's end; a block that never ends stores nothing. The
  destinations keep no lvalue, so this is judged as `VolTouch` judges a
  lost designation, by the bits (`Block.VolBits`): an output `u.i` of
  `union { volatile int v; int i; } u` touches no volatile bit, since
  `i` covers each byte of `v` too. -/
  | asmRetVolUB {info ins hist rs ds k a stk m outs ops m₁ m₂ vs p ty c al b off blk} :
      (E.asm info).allowed (Event.eraseLog (m.histView log)) ins (Event.eraseLog hist) (.asmRet outs ops none) → m.AsmOps (E.area log) (asmMemory info) rs ops m₁ →
      OfAbiList L.target (L.comps a.unit) (L.enums a.unit) m₁ (ds.map (·.2.ty)) outs m₂ vs → (p, ty) ∈ ds → accessOf L.target (L.enums a.unit) ty = some (c, al) →
      m₂.Resolve (m₂.norm p) c.size al b off → m₂.blocks b = some blk → VolTouch ⟨L, a⟩ none blk off c.size (fun _ => 255) →
      Step (.wait (.asm info ins hist rs ds k a :: stk) m) (some (.asmRet outs ops none)) .wrong

end Semantics

/-- The open semantics of linked units `L` in an environment specified
by `E`. Its states are a `State` and the trace so far (the environment's
state, which its contracts see projected, `Mem.histView`, and with
the layout witnesses erased, `Event.eraseLog`: `Contract.allowed`, `AsmContract.allowed`
and `EnvSpec.topLevel`), each step extending
the trace with its event. The units are quiescent, and may stop, when the
environment has control and nothing is pending (`.wait []`: no external
call and no `asm` block); a terminated process is final too. -/
def openLTS (L : Linked) (E : EnvSpec) : LTS (State × List Event) Event where
  step := fun c l c' => Step L E c.2 c.1 l c'.1 ∧ c'.2 = c.2 ++ l.toList
  final := fun c => match c.1 with | .wait [] _ => True | .halted => True | _ => False
  ub := fun c => match c.1 with | .wrong => True | _ => False
  envBad := fun c => match c.1 with | .envWrong => True | _ => False
  trap := fun c => match c.1 with | .trapped => True | _ => False
  fault := fun c => match c.1 with | .refused => True | _ => False

/-- The initial states of the open semantics, for units that link
(`Linked.WF`), with the empty trace: a startup memory, with the
environment in control, or undefined behaviour if a static initialiser is
undefined (`StartupOK`: an address outside its object, an undefined
operation in the typed initialiser). -/
def openInit (L : Linked) (c : State × List Event) : Prop :=
  L.WF ∧ c.2 = [] ∧ ∃ m, InitMem L m ∧ ((StartupOK L m ∧ c.1 = .wait [] m) ∨ (¬ StartupOK L m ∧ c.1 = .wrong))

end VerifiedCC.C
