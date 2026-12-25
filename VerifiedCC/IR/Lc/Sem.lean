/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc
import VerifiedCC.IR.VaEntry
import VerifiedCC.IR.Instr.Sem
import VerifiedCCSpec.C.Step

/-!
# The semantics of `Lc`

`docs/design/COMPILER-ARCH.md`, *Lowering* (decisions D1, D2): an open
semantics of a list of `Lc` units interacting with an environment, with
the C semantics' values, memory, events and environment (`C.Val`,
`C.Mem`, `C.Event`, `C.EnvSpec`). It has the shape of the C semantics
(`VerifiedCCSpec/C/Step.lean`) with structured statements in place of the
frontend's, so that the lowering's simulation relates equal memories:

* statements run with an explicit continuation (`Cont`): the rest of a
  sequence, the `block`s and `loop`s an `exit` can leave, and the
  `scope`s whose slot instances are freed on every way out;
* instructions are the shared rules (`IR.InstrStep`,
  `IR.VolInstrStep` for a volatile access, with its event, and
  `IR.AtomVolInstrStep` for an atomic access that hits a volatile bit,
  with its event, `atomVol`) over the activation's slots and
  temporaries; one with no step is undefined
  (`instrUB`, `volUB`), as a redex of the C semantics in its coverage
  with no rule is (`RedInSlice`, `Step.exprUB`; for a volatile access,
  `VolRedex` and `RevealPick`, `Step.volUB`: a volatile `_Complex` read
  is outside it). The exception is a failed exposure of a valid operand
  (`Cfg.ExposeFails`), which has no step but refuses silently, a fault
  (`exposeRefused`);
* calls are the C semantics' `CallStep`: a call through a pointer to a
  function block that one of the units defines runs that function, with
  no event (so calls between linked units are internal); one to a
  function of the environment is an `extCall` with ABI values
  (`Cfg.ToAbiList`, the C semantics' `C.ToAbiList` at the IR types), sharing what is reachable (`Mem.ExposeClosure`);
* returns, the environment's responses (`extRet`, `callIn`, `exit`,
  `abort`, the silent step, `envStep`) and its memory operations
  (`Mem.EnvOps`) correspond to the C semantics' through the ABI
  lowering, and so does what counts as a contract violation
  (`EnvViolation`), which is not C's: `Lc` does not check the library
  clauses of the external functions' contracts, which the C semantics
  reads at the calling unit's edition, nor that a value is one of its C
  type (a `_Bool` result of 2). From related states, a response
  that is an `Lc` violation is a C violation, and one that `Lc` takes
  as an ordinary step may be a C violation, when a check only C makes
  fails, and `Lower.correct` maps it so
  (`Proof/Lower/SimEnv.lean`).

Symbols are resolved as in the C semantics (`C.Linked.syms`,
`C.symOf`): block `i` of the startup memory is symbol `i` of `syms`, the
units' symbols in order of first declaration, so the startup memories of
`Lc` units and of their C sources are the same (`C.InitMem`).

Owner: lane A.
-/

namespace VerifiedCC.IR.Lc

open VerifiedCC.IR VerifiedCC.C VerifiedCC.Sem
open LeanCFrontend
open LeanCFrontend.Ast (CType)

/-! ### Symbols -/

/-- The symbol a reference of unit `u` denotes (`C.symOf`: one with
external linkage is the program's, one with internal linkage the
unit's). -/
def symOfRef (u : Nat) (g : SymRef) : Sym := if g.internal then ⟨some u, g.name⟩ else ⟨none, g.name⟩

/-- Every symbol of the linked units, once each, in order of first
declaration (`C.Linked.syms`), then the units' string literals (`strs`,
each of its unit), so that block `i` of the startup memory is static
object `i` (`C.Linked.statics`). -/
def syms (us : List Unit) : List Sym :=
  dedup (us.zipIdx.flatMap (fun (U, u) => U.syms.map (symOfRef u)) ++
    us.zipIdx.flatMap fun (U, u) => U.strs.map fun s => ⟨some u, s⟩)

/-- The block of the symbol that reference `g` of unit `u` denotes
(`C.Linked.resolve`). -/
def resolve (us : List Unit) (u : Nat) (g : SymRef) : Option BlockId :=
  let s := symOfRef u g
  if s ∈ syms us then some ((syms us).idxOf s) else none

/-- The function `sym` that unit `u` defines (`C.Linked.funDefIn`). -/
def funcIn (us : List Unit) (u : Nat) (sym : String) : Option Func :=
  match us[u]? with
  | some U => U.funcs.find? (·.name.name == sym)
  | none => none

/-! ### States -/

/-- A function activation: its unit, its definition, the current
instances of its slots and its temporaries. -/
structure Act where
  unit : Nat
  fn : Func
  slots : Slots
  temps : Cfg.Temps
  /-- A variadic activation's areas and initial offsets (`C.Act.va`,
  `IR.VaEntry`); `none` for every other. -/
  va : Option C.VaFrame := none
  /-- The result objects of the calls of `Stmt.callMem` (Quake Q5 PR
  C2-low) since the last `Stmt.endFull`, oldest first, which the next
  `endFull` frees, or else the activation's return, after its scopes'
  blocks. Lowered code runs no jump between a `callMem` and its
  `endFull` (the arguments have no effect, and the callee is evaluated
  before the call), so there these are the current full expression's
  (`C.ExprCont.tmps`); `Lc` itself has no full expressions, and keeps
  objects a jump leaves behind until the next `endFull`. -/
  tmps : List BlockId := []

/-- The evaluation context of an activation. -/
def Act.ctx (us : List Unit) (a : Act) : Cfg.Ctx := { sym := resolve us a.unit, slot := a.slots, va := a.va }

/-- Store a call's result in its destination, if it has one. -/
def Act.setDst (a : Act) : Option ATemp → Val → Act
  | some d, v => { a with temps := a.temps.set d v }
  | none, _ => a

/-- The activation at the entry of function `fn` of unit `u`, called with
the arguments `vs`, before its slot parameters are bound: no temporary
assigned but the temp entry parameter (`Func.resParam`), which holds the
first argument (`Cfg.Temps.start`). -/
def Act.start (u : Nat) (fn : Func) (vs : List Val) : Act :=
  { unit := u, fn, slots := fun _ => none, temps := Cfg.Temps.start fn.resParam vs }

/-- Statement continuations, within one activation. -/
inductive Cont where
  /-- The end of the function body: return. -/
  | stop
  /-- Then run `s`. -/
  | seq (s : Stmt) (k : Cont)
  /-- The end of a `block`; `exit 0` inside it continues here. -/
  | block (k : Cont)
  /-- The end of one iteration of `loop body`; `exit 0` inside it leaves
  the loop. -/
  | loop (body : Stmt) (k : Cont)
  /-- Leaving a `scope` ends the lifetimes of its slot instances `bs`
  (C11 6.2.4p6), by any way out. -/
  | scope (bs : List BlockId) (k : Cont)

/-- The slot instances the activation frees when it returns, innermost
scope first (`C.Cont.scopes`). -/
def Cont.scopes : Cont → List BlockId
  | .stop => []
  | .seq _ k | .block k | .loop _ k => k.scopes
  | .scope bs k => bs ++ k.scopes

/-- `exit n`: the slot instances it frees (innermost first) and the
continuation after the `n + 1`-th enclosing `block` or `loop`. -/
def Cont.exitOut : Nat → Cont → Option (List BlockId × Cont)
  | _, .stop => none
  | n, .seq _ k => k.exitOut n
  | n, .scope bs k => (k.exitOut n).map fun (bs', k') => (bs ++ bs', k')
  | 0, .block k | 0, .loop _ k => some ([], k)
  | n + 1, .block k | n + 1, .loop _ k => k.exitOut n

/-! ### Jumps (`C.Cont.base`, `C.keptPart`, `C.Enter`) -/

/-- The outermost frame of an activation's continuation: the end of the
function body, with the parameters' scope (the outermost `scope`, with
whatever runs after it dropped: nothing does, as the function returns). -/
def Cont.base : Cont → Cont
  | .stop => .stop
  | .seq _ k | .block k | .loop _ k => k.base
  | .scope bs k => match k.base with
    | .stop => .scope bs .stop
    | b => b

/-- Add the block `b` at the end of the instances of the outermost scope
of an activation's continuation, the parameters' scope `.scope bs
.stop` (as `C.Cont.addBase`'s `.endBlock bs .stop`; a continuation with
no such frame keeps no new block, as in C): the block of an `alloca`.
It survives every exit from an
inner scope (`exit`, `goto`, the end of a scope); it dies with the
outermost frame: at a return, after the instances of every inner scope,
or when falling off the end of the body (`skipScope` ends the outermost
frame before `skipStop` returns). Among the `alloca` blocks, the older
dies first (allocation order). -/
def Cont.addBase (b : BlockId) : Cont → Cont
  | .stop => .stop
  | .seq s k => .seq s (k.addBase b)
  | .block k => .block (k.addBase b)
  | .loop body k => .loop body (k.addBase b)
  | .scope bs .stop => .scope (bs ++ [b]) .stop
  | .scope bs k => .scope bs (k.addBase b)

/-- The current instances of the slots `ss` of a scope, if they are
among the instances `keep` of the scopes the jump starts in: the scope
encloses the jump, and stays (`C.keptOf`). -/
def keptOf (a : Act) (keep : List BlockId) (ss : List SlotId) : Option (List BlockId) :=
  ss.mapM fun s => match a.slots s with
    | some b => if b ∈ keep then some b else none
    | none => none

/-- The part of the path to a `goto`'s target that the jump does not
leave, on top of `k`, and the rest of the path (`C.keptPart`). -/
def keptPart (a : Act) (keep : List BlockId) : List PathFrame → Cont → Cont × List PathFrame
  | [], k => (k, [])
  | .seq b :: fs, k => keptPart a keep fs (.seq b k)
  | .block :: fs, k => keptPart a keep fs (.block k)
  | .loop b :: fs, k => keptPart a keep fs (.loop b k)
  | .scope ss :: fs, k => match keptOf a keep ss with
    | some bs => keptPart a keep fs (.scope bs k)
    | none => (k, .scope ss :: fs)

/-- A jump enters the frames `fs` (outermost first) on top of `k`: every
scope on the way in gets new instances of its slots, in order
(`C.Enter`). -/
inductive Enter : Act → Mem → List PathFrame → Cont → Act → Mem → Cont → Prop
  | nil {a m k} : Enter a m [] k a m k
  | seq {a m b fs k a' m' k'} : Enter a m fs (.seq b k) a' m' k' → Enter a m (.seq b :: fs) k a' m' k'
  | block {a m fs k a' m' k'} : Enter a m fs (.block k) a' m' k' → Enter a m (.block :: fs) k a' m' k'
  | loop {a m b fs k a' m' k'} : Enter a m fs (.loop b k) a' m' k' → Enter a m (.loop b :: fs) k a' m' k'
  | scope {a m ss fs k σ₁ m₁ bs a' m' k'} : AllocSlots a.fn.slots (a.fn.tables.declTy a.unit) a.slots m ss σ₁ m₁ bs →
      Enter { a with slots := σ₁ } m₁ fs (.scope bs k) a' m' k' → Enter a m (.scope ss :: fs) k a' m' k'

/-- The slots of the scopes on the path `fs` are declared: a jump that
cannot enter them is undefined, as `scopeUB` is (`C.PathSized`). -/
def PathSized (a : Act) (fs : List PathFrame) : Prop :=
  ∀ ss, PathFrame.scope ss ∈ fs → ∀ s ∈ ss, (slotDecl a.fn.slots s).isSome

/-- Call-stack frames (`C.Frame`). -/
inductive Frame where
  /-- A caller of the units, waiting for the result of a call into `dst`. -/
  | internal (dst : Option ATemp) (k : Cont) (a : Act)
  /-- An external call to `f` in progress, with its arguments, what has
  happened during it (for its contract), its result type, and the caller. -/
  | pending (f : String) (args : List AbiVal) (hist : List Event) (ret : Option AbiTy) (dst : Option ATemp)
      (k : Cont) (a : Act)

inductive State where
  | stmt (s : Stmt) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
  /-- The activation returns `v`; the slot instances of `k` are still
  alive. -/
  | ret (v : Val) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
  /-- The environment has control. -/
  | wait (stk : List Frame) (m : Mem)
  | wrong
  | envWrong
  | halted
  /-- The program has trapped (`Stmt.trap`, `C.State.trapped`). -/
  | trapped
  /-- The units refused (`C.State.refused`): a fault. At a handover, where
  a placement-dependent preparation (for example a return's ABI value,
  `ToAbiRet`) has no witness at the memory but has one at some choice of
  addresses, or where the shared dead fragments cannot all be resolved;
  or at an exposure instruction whose fragments cannot all be exposed
  (`exposeRefused`). -/
  | refused

/-- Record an event in the history of the innermost pending external
call, past the frames of internal calls above it (`C.recordEv`). -/
def recordEv : List Frame → Event → List Frame
  | .pending f args hist rt dst k a :: stk, ev => .pending f args (hist ++ [ev]) rt dst k a :: stk
  | .internal dst k a :: stk, ev => .internal dst k a :: recordEv stk ev
  | [], _ => []

/-- The response is allowed, after the trace `log`, by the top-level
caller's contract when no call is pending (`C.ContractOK`), which sees
the shared view (`C.Mem.sharedView`) of the memory `m` the rule gives
(before the response, or for a `callIn` after its operations), the
view at the last handoff to the environment (`C.Mem.lastView`, #699: `Lc`
keeps the views as C does, `C.Mem.pushView` at a call out,
`C.Mem.popView` at its return, `C.Mem.recordRet` at a return) and the
trace projected by `m`'s masks and erased (`Event.eraseLog
(m.histView log)`, #699). `Lc` does
not check the library clauses of a function's contract (`C.Contract`:
its precondition, its permitted responses), which `C.ContractOK` and
`C.CallStep.external` read at the calling unit's edition, which `Lc`
does not have: where C checks one and it fails, C is undefined (a
failed precondition, `C.Step.callUB`, `C.Step.callPreUB`) or the environment has broken its
contract (a forbidden response, `C.EnvViolation`), which every `Lc`
behaviour extending C's trace to that point refines (`Beh.Improves`:
C's trace up to the undefined step, or up to and including the
offending response, is a prefix of the `Lc` one). -/
def ContractOK (E : EnvSpec) (log : List Event) (m : C.Mem) : List Frame → Event → Prop
  | [], ev => E.topLevel (Event.eraseLog (m.histView log)) m.lastView m.sharedView ev.erase
  | _, _ => True

section Semantics

variable (us : List Unit) (E : EnvSpec)

/-- A call instruction whose callee and arguments are evaluated: into a
function of the units (no event), or to the environment (`C.CallStep`). -/
inductive CallStep (log : List Event) : Act → Cont → List Frame → Mem → Instr → Option Event → State → Prop
  /-- A call of a function defined by one of the units (C11 6.5.2.2p4–10):
  the call's signature must fit the definition's (`IR.SigFits`: be it,
  6.5.2.2p9, the slice asking for identical types; for a variadic
  definition, start with it); no argument may be indeterminate (an
  explicit restriction); the first argument initialises the temp entry
  parameter (`Func.resParam`, `Act.start`), if the definition has one; of
  the arguments after it (`Func.slotArgs`), the named parameters' are
  allocated and assigned, and, for a variadic definition, the rest laid out as
  `C.CallStep.internalVa` lays them out (`IR.VaEntry`, whose blocks the
  activation's outermost scope holds after the parameters'). -/
  | internal {a k stk m dst f sig args v vs b u sym fn σ' m' bs va bva m''} :
      Cfg.calleeVal instrSem (a.ctx us) a.temps f = some v →
      Cfg.evalList instrSem (a.ctx us) a.temps args = some vs →
      CalleeBlock m v b (.function (some u) sym) → funcIn us u sym = some fn → SigFits fn.va fn.sig sig →
      (∀ x ∈ vs, ¬ x.Indet) →
      BindParams fn.slots (fn.tables.declTy u) (fun _ => none) m fn.params (namedArgs fn.va fn.params.length (fn.slotArgs vs)) σ' m' bs →
      VaEntry LeanCFrontend.Target.x86_64_linux a.unit fn.va sig.vaTys ((fn.slotArgs vs).drop fn.params.length) m' bs va bva m'' →
      CallStep log a k stk m (.call dst f sig args) none
        (.stmt fn.body (.scope bva .stop) { Act.start u fn vs with slots := σ', va } (.internal dst k a :: stk) m'')
  /-- A call of a function of the environment: the arguments become ABI
  values, what they reach is shared, and the environment has control.
  The C semantics also checks the contract's precondition, at the
  calling unit's edition (a call that violates it is undefined,
  `C.CallStep.external`, `C.Step.callUB` and `C.Step.callPreUB`, which every `Lc` behaviour
  extending C's trace to the call refines, `Beh.Improves`), and checks the call against
  the environment's definition of `sym`, fixed for the execution by the
  first call (`C.ExtCallOK`, recorded in `Mem.extCalls`); `Lc` has no C
  types to check it with, so it neither checks nor records it (its
  memories keep the startup `extCalls`), and `Lower.correct` relates
  memories equal but for `extCalls`. The precondition sees the shared
  view, which has no `extCalls` (`C.Mem.sharedView`), so it cannot tell
  the two apart. What
  `Lc` checks instead is the call's signature against every
  declaration of `sym` in the units (`ExtSigOK`, lane E6), which C's
  check implies (`Proof.Common.extSigOK_of_extCallOK`): otherwise the call
  is undefined (`callUB`). -/
  | external {a k stk m dst f sig args v vs b sym m₁ abis m₂ m₃ w} :
      Cfg.calleeVal instrSem (a.ctx us) a.temps f = some v →
      Cfg.evalList instrSem (a.ctx us) a.temps args = some vs →
      CalleeBlock m v b (.function none sym) → ExtSigOK (us.map (·.decls)) sym sig →
      Cfg.ToAbiList m ((args.map (·.1)).zip vs) m₁ abis → abis.length = vs.length →
      m₁.ExposeClosure vs m₂ → m₂.RevealShared m₃ →
      CallStep log a k stk m (.call dst f sig args) (some (.extCall sym abis w))
        (.wait (.pending sym abis [] sig.abiRet dst k a :: stk) m₃.pushView)
  /-- The refusal for want of a placement: the callee is an external
  function with an agreeing signature, the preparation's placement-free
  shape (at `m` with some addresses chosen that could be a placement,
  `Mem.withAddrs`, `Mem.ShapeAddrs`) holds, the preparation at `m` does
  not; the IR consults no contract. The C call it matches is refused
  (`C.CallStep.placeRefused`) where the contract's precondition holds at
  some completion (`C.ExtPreSome`) and undefined
  (`C.Step.callPreCompUB`) where it holds at none. -/
  | placeRefused {a k stk m dst f sig args v vs b sym f' m₁ abis m₂} :
      Cfg.calleeVal instrSem (a.ctx us) a.temps f = some v →
      Cfg.evalList instrSem (a.ctx us) a.temps args = some vs →
      CalleeBlock m v b (.function none sym) → ExtSigOK (us.map (·.decls)) sym sig →
      m.ShapeAddrs f' →
      Cfg.ToAbiList (m.withAddrs f') ((args.map (·.1)).zip vs) m₁ abis → abis.length = vs.length →
      m₁.ExposeClosure vs m₂ →
      (¬ ∃ m₁ abis m₂ m₃, Cfg.ToAbiList m ((args.map (·.1)).zip vs) m₁ abis ∧ abis.length = vs.length ∧
        m₁.ExposeClosure vs m₂ ∧ m₂.RevealShared m₃) →
      CallStep log a k stk m (.call dst f sig args) none .refused

/-- The ABI type the environment's result for a `Stmt.callMem` call is
read at: INTEGER bits of 64 (psABI §3.2.3), read as an integer, which
changes no memory; the caller discards them and copies the result from
its object (as `C.ExtRetVal` reads the result from `C.Act.outDest`). -/
def memRetTy : AbiTy := ⟨.int .b64 false, false⟩

/-- The activation of the caller of a `Stmt.callMem` call whose result
object is the block `bt`: `dst` holds its address, and the full
expression keeps it (`Act.tmps`). -/
def Act.withRes (a : Act) (dst : Temp .ptr) (bt : BlockId) : Act :=
  { a with temps := a.temps.set ⟨.ptr, dst⟩ (.ptr (.blk bt 0 .whole)), tmps := a.tmps ++ [bt] }

/-- A `Stmt.callMem` call whose callee and arguments are evaluated (Quake
Q5 PR C2-low; C's `CallStep.internalMem`, `externalMem`, `placeRefused`
and `placeMemRefused`). As `CallStep`, but the call allocates the result
object, `n` bytes at `al` of no declared type (`.untyped`), and passes
its address first. -/
inductive CallMemStep (log : List Event) (a : Act) (k : Cont) (stk : List Frame) (m : Mem) (dst : Temp .ptr)
    (f : Callee) (sig : Sig) (n al : Nat) (args : List AExpr) : Option Event → State → Prop
  /-- A call of a function defined by one of the units (C's
  `CallStep.internalMem`): after the arguments, the result object is
  allocated, then the callee is entered with its address as the value of
  its temp entry parameter (`Func.resParam`) and the arguments bound to
  its parameters. The callee is not variadic. -/
  | internal {v vs b u sym fn m₀ bt σ' m' bs} :
      Cfg.calleeVal instrSem (a.ctx us) a.temps f = some v →
      Cfg.evalList instrSem (a.ctx us) a.temps args = some vs →
      CalleeBlock m v b (.function (some u) sym) → funcIn us u sym = some fn → fn.va = none → fn.sig = sig →
      (∀ x ∈ vs, ¬ x.Indet) →
      m.alloc n al .untyped (.object true) .unit false = (m₀, bt) →
      BindParams fn.slots (fn.tables.declTy u) (fun _ => none) m₀ fn.params
        (fn.slotArgs (.ptr (.blk bt 0 .whole) :: vs)) σ' m' bs →
      CallMemStep log a k stk m dst f sig n al args none
        (.stmt fn.body (.scope bs .stop) { Act.start u fn (.ptr (.blk bt 0 .whole) :: vs) with slots := σ' }
          (.internal none k (a.withRes dst bt) :: stk) m')
  /-- A call of a function of the environment (C's
  `CallStep.externalMem`): the arguments are prepared as `CallStep.external`
  prepares them, then the result object is allocated, placed
  (`Mem.Reveal`) and shared, never exposed, and its address passed first
  as INTEGER bits. -/
  | external {v vs b sym m₁ abis m₂ m₃ m₃' bt m₄ a₀ blkT w} :
      Cfg.calleeVal instrSem (a.ctx us) a.temps f = some v →
      Cfg.evalList instrSem (a.ctx us) a.temps args = some vs →
      CalleeBlock m v b (.function none sym) → ExtSigOK (us.map (·.decls)) sym sig →
      Cfg.ToAbiList m ((args.map (·.1)).zip vs) m₁ abis → abis.length = vs.length →
      m₁.ExposeClosure vs m₂ → m₂.RevealShared m₃ →
      m₃.alloc n al .untyped (.object true) .unit false = (m₃', bt) →
      m₃'.Reveal bt m₄ a₀ → m₄.blocks bt = some blkT →
      CallMemStep log a k stk m dst f sig n al args (some (.extCall sym (.mk 64 (BitVec.ofNat 64 a₀) :: abis) w))
        (.wait (.pending sym (.mk 64 (BitVec.ofNat 64 a₀) :: abis) [] (some memRetTy) none k (a.withRes dst bt) :: stk)
          (m₄.update bt { blkT with shared := true }).pushView)
  /-- The refusal for want of a placement of the arguments, as
  `CallStep.placeRefused` (C's `CallStep.placeRefused`). -/
  | placeRefused {v vs b sym f' m₁ abis m₂} :
      Cfg.calleeVal instrSem (a.ctx us) a.temps f = some v →
      Cfg.evalList instrSem (a.ctx us) a.temps args = some vs →
      CalleeBlock m v b (.function none sym) → ExtSigOK (us.map (·.decls)) sym sig →
      m.ShapeAddrs f' →
      Cfg.ToAbiList (m.withAddrs f') ((args.map (·.1)).zip vs) m₁ abis → abis.length = vs.length →
      m₁.ExposeClosure vs m₂ →
      (¬ ∃ m₁ abis m₂ m₃, Cfg.ToAbiList m ((args.map (·.1)).zip vs) m₁ abis ∧ abis.length = vs.length ∧
        m₁.ExposeClosure vs m₂ ∧ m₂.RevealShared m₃) →
      CallMemStep log a k stk m dst f sig n al args none .refused
  /-- The refusal for want of a placement of the result object (C's
  `CallStep.placeMemRefused`): the arguments are prepared, and no
  `Mem.Reveal` gives the fresh object an address. -/
  | placeMemRefused {v vs b sym m₁ abis m₂ m₃ m₃' bt} :
      Cfg.calleeVal instrSem (a.ctx us) a.temps f = some v →
      Cfg.evalList instrSem (a.ctx us) a.temps args = some vs →
      CalleeBlock m v b (.function none sym) → ExtSigOK (us.map (·.decls)) sym sig →
      Cfg.ToAbiList m ((args.map (·.1)).zip vs) m₁ abis → abis.length = vs.length →
      m₁.ExposeClosure vs m₂ → m₂.RevealShared m₃ →
      m₃.alloc n al .untyped (.object true) .unit false = (m₃', bt) →
      (¬ ∃ m₄ a₀, m₃'.Reveal bt m₄ a₀) →
      CallMemStep log a k stk m dst f sig n al args none .refused

/-- The function at address `fa` the environment may call
(`C.CallInTarget`): a live function block of the units revealed at `fa`,
shared with the environment, of a function that is not variadic
(`C.CallInTarget` asks `d.type.variadic = false`: a call in to a variadic
definition is the no-target violation). -/
def CallInTarget (m : Mem) (fa : Nat) (u : Nat) (fn : Func) : Prop :=
  ∃ b blk f, m.blocks b = some blk ∧ blk.alive ∧ blk.shared ∧ blk.addr = some fa ∧
    blk.kind = .function (some u) f ∧ funcIn us u f = some fn ∧ fn.va = none

theorem CallInTarget.va {m : Mem} {fa u : Nat} {fn : Func} (h : CallInTarget us m fa u fn) : fn.va = none :=
  let ⟨_, _, _, _, _, _, _, _, _, h⟩ := h; h

/-- The shape rule for a return (`C.RetShape`): with a pending call, its
result type's (`Cfg.RetFits`); with none, any result but an `unread`
one. -/
def RetShape : List Frame → Option AbiVal → Prop
  | _, some (.unread ..) => False
  | .pending _ _ _ rt _ _ _ :: _, r => Cfg.RetFits (rt.map (·.ty)) r
  | _, _ => True

/-- At a pending call, a result of its type's shape fits. -/
theorem retShape_pending {f args hist rt dst k a stk} {r : Option AbiVal} (h : Cfg.RetFits (rt.map (·.ty)) r) :
    RetShape (.pending f args hist rt dst k a :: stk) r := by
  match r, h with
  | none, h => exact h
  | some (.mk ..), h | some (.sse ..), h | some (.agg ..), h => exact h
  | some (.unread ..), h => cases rt <;> exact h.elim

/-- The shape rule for a call in (`C.CallInShape`): where no function may
be called, any arguments; at a function, its parameters' shapes. -/
def CallInShape (m : Mem) (fa : Nat) (args : List AbiVal) : Prop :=
  (¬ ∃ u fn, CallInTarget us m fa u fn) ∨
    ∃ u fn, CallInTarget us m fa u fn ∧ Cfg.ArgsFit fn.paramTys args

/-- The environment broke its contract with `ev`, after the trace `log`
(`C.EnvViolation`). A response without the shapes of the pending call's
result or the callee's parameters is none (`RetShape`, `CallInShape`).
An `envStep` needs a pending call. -/
def EnvViolation (log : List Event) (stk : List Frame) (m : Mem) : Event → Prop
  | .extRet r ops => RetShape stk r ∧ (m.EnvBadOps (E.area log) ops ∨ ∃ m₁, m.EnvOps (E.area log) ops m₁ ∧
      ((∀ f args hist rt dst k a stk', stk ≠ .pending f args hist rt dst k a :: stk') ∨
        ¬ ContractOK E log m stk (.extRet r ops) ∨
        (∃ f args hist rt dst k a stk', stk = .pending f args hist rt dst k a :: stk' ∧
          ¬ ∃ m₂ v, Cfg.OfAbiRet m₁ rt r m₂ v) ∨
        RetBreach log m₁))
  | .callIn f args ops lo w => (CallInShape us m f args ∧ m.EnvBadOps (E.area log) ops) ∨
      ∃ m₁, m.EnvOps (E.area log) ops m₁ ∧ CallInShape us m₁ f args ∧
        (¬ ContractOK E log m₁ stk (.callIn f args ops lo w) ∨ (¬ ∃ u fn, CallInTarget us m₁ f u fn) ∨
          (∃ u fn, CallInTarget us m₁ f u fn ∧ ¬ ∃ m₂ vs, Cfg.OfAbiList m₁ fn.abiParams args m₂ vs) ∨
          m₁.EnvMeets lo w)
  | ev@(.exit _ ops) | ev@(.abort ops) => m.EnvBadOps (E.area log) ops ∨ ∃ m₁, m.EnvOps (E.area log) ops m₁ ∧ ¬ ContractOK E log m stk ev
  | .envStep ops => m.EnvBadOps (E.area log) ops ∨ ∃ m₁, m.EnvOps (E.area log) ops m₁ ∧
      ((∀ f args hist rt dst k a stk', stk ≠ .pending f args hist rt dst k a :: stk') ∨
        ¬ ContractOK E log m stk (.envStep ops))
  | _ => False

variable (log : List Event)

/-- The step relation, after the trace `log` of the execution so far
(which the contracts see, as in `C.Step`). -/
inductive Step : State → Option Event → State → Prop
  -- The end of a statement.
  | skipSeq {s k a stk m} : Step (.stmt .skip (.seq s k) a stk m) none (.stmt s k a stk m)
  | skipBlock {k a stk m} : Step (.stmt .skip (.block k) a stk m) none (.stmt .skip k a stk m)
  | skipLoop {body k a stk m} : Step (.stmt .skip (.loop body k) a stk m) none (.stmt (.loop body) k a stk m)
  /-- Leaving a scope frees its slot instances (C11 6.2.4p6). -/
  | skipScope {bs k a stk m} : Step (.stmt .skip (.scope bs k) a stk m) none (.stmt .skip k a stk (m.freeAll bs))
  /-- Reaching the end of a function returns no value (`.void`), also
  from a non-`void` function (C11 6.9.1p12, the C semantics' `nullStop`):
  only a use of the value by the caller is undefined. -/
  | skipStop {a stk m} : Step (.stmt .skip .stop a stk m) none (.ret .void .stop a stk m)
  -- Statements.
  | seq {s₁ s₂ k a stk m} : Step (.stmt (.seq s₁ s₂) k a stk m) none (.stmt s₁ (.seq s₂ k) a stk m)
  /-- An instruction other than a call or a volatile access (`IR.InstrStep`). -/
  | instr {i k a stk m ρ' m'} : InstrStep (a.ctx us) a.temps i m ρ' m' →
      Step (.stmt (.instr i) k a stk m) none (.stmt .skip k { a with temps := ρ' } stk m')
  /-- An instruction other than a call or a volatile access with no step
  is undefined (see each `InstrStep` rule), but for a failed exposure
  (`exposeRefused`). -/
  | instrUB {i k a stk m} : Cfg.isCall i = false → Cfg.isVol i = false → (¬ ∃ ρ' m', InstrStep (a.ctx us) a.temps i m ρ' m') →
      (¬ ∃ ev ρ' m', AtomVolInstrStep (a.ctx us) a.temps i m ev ρ' m') →
      ¬ Cfg.ExposeFails (fun e => e.eval (a.ctx us) a.temps) m i → Step (.stmt (.instr i) k a stk m) none .wrong
  /-- A `va_arg` with no step once some addresses not yet revealed are
  fixed (`Mem.RevealMore`) is undefined, as the C semantics' `RedUB.placed`
  makes it: reading `gp_offset` (or `fp_offset`, or a pointer member that is
  not one pointer's fragments) from a pointer's bytes reveals its block, and
  the placement is the implementation's choice, so the read must be defined
  for every placement, not for some. -/
  | vaArgPlacedUB {i k a stk m m₁} : i.isVaArg = true → Mem.RevealMore m m₁ →
      (¬ ∃ ρ' m', InstrStep (a.ctx us) a.temps i m₁ ρ' m') →
      Step (.stmt (.instr i) k a stk m) none .wrong
  /-- A failed exposure (`Cfg.ExposeFails`) refuses: a fault, never
  undefined behaviour. The operand is a valid range of a live object
  (any one, not only a returned object), but `Mem.ExposeFrags` has no
  witness for its bytes. A dead fragment may have no address to reveal,
  and a live fragment with an offset past its block's end cannot be
  converted (`PtrToInt`), whatever the placement. The lowering no longer
  emits the instruction: a memory return's exposure is its return's
  (`Cfg.RetExpose`). -/
  | exposeRefused {p n k a stk m} : Cfg.ExposeFails (fun e => e.eval (a.ctx us) a.temps) m (.exposeFrags p n) →
      Step (.stmt (.instr (.exposeFrags p n)) k a stk m) none .refused
  /-- A volatile access (`IR.VolInstrStep`), with its event, appended to
  the innermost pending external call's history (`recordEv`), which the
  frame carries for the correspondence with `C.Step.vol`. -/
  | vol {i k a stk m ev ρ' m'} : VolInstrStep (a.ctx us) a.temps i m ev ρ' m' →
      Step (.stmt (.instr i) k a stk m) (some ev) (.stmt .skip k { a with temps := ρ' } (recordEv stk ev) m')
  /-- An atomic access that hits a volatile bit (`IR.AtomVolInstrStep`;
  docs/design/ATOMICS.md, A5-1c-ii), with its event, recorded as `vol`'s
  (`C.Step.atomicVol` with the `hit` rules). -/
  | atomVol {i k a stk m ev ρ' m'} : AtomVolInstrStep (a.ctx us) a.temps i m ev ρ' m' →
      Step (.stmt (.instr i) k a stk m) (some ev) (.stmt .skip k { a with temps := ρ' } (recordEv stk ev) m')
  /-- A volatile access with no step is undefined (as `C.Step.volUB` is
  for a redex its volatile rules cover, `VolRedex`, `RevealPick`). -/
  | volUB {i k a stk m} : Cfg.isVol i = true → (¬ ∃ ev ρ' m', VolInstrStep (a.ctx us) a.temps i m ev ρ' m') →
      Step (.stmt (.instr i) k a stk m) none .wrong
  | call {i k a stk m l s} : CallStep us log a k stk m i l s → Step (.stmt (.instr i) k a stk m) l s
  /-- A call that cannot be made is undefined (`C.Step.callUB`): the
  callee is not a live function, its signature differs, an argument has
  no value or is indeterminate, or the parameters cannot be placed. -/
  | callUB {i k a stk m} : Cfg.isCall i = true → (¬ ∃ l s, CallStep us log a k stk m i l s) →
      Step (.stmt (.instr i) k a stk m) none .wrong
  /-- A call whose result is returned in memory (`CallMemStep`; Quake Q5
  PR C2-low). -/
  | callMem {dst f sig n al args k a stk m l s} : CallMemStep us log a k stk m dst f sig n al args l s →
      Step (.stmt (.callMem dst f sig n al args) k a stk m) l s
  /-- Such a call that cannot be made is undefined, as `callUB`. -/
  | callMemUB {dst f sig n al args k a stk m} : (¬ ∃ l s, CallMemStep us log a k stk m dst f sig n al args l s) →
      Step (.stmt (.callMem dst f sig n al args) k a stk m) none .wrong
  /-- The end of a full expression frees the result objects of the
  `callMem`s since the last `endFull` (`Act.tmps`), oldest first (as C's
  `Step.tmpsEnd`, `Mem.freeAll`, for lowered code). -/
  | endFull {k a stk m} : Step (.stmt .endFull k a stk m) none (.stmt .skip k { a with tmps := [] } stk (m.freeAll a.tmps))
  /-- A conditional branches on its condition's truth value (C11
  6.8.4.1p2, `C.truth`). -/
  | ite {w s} {c : Expr (.int w s)} {s₁ s₂ k a stk m v} {b : Bool} : c.eval (a.ctx us) a.temps = some v → truth m v = some b →
      Step (.stmt (.ite c s₁ s₂) k a stk m) none (.stmt (if b then s₁ else s₂) k a stk m)
  /-- Branching on an indeterminate value, or one with no value, is
  undefined (`C.Step.condUB`). -/
  | iteUB {w s} {c : Expr (.int w s)} {s₁ s₂ k a stk m} : (∀ v, c.eval (a.ctx us) a.temps = some v → truth m v = none) →
      Step (.stmt (.ite c s₁ s₂) k a stk m) none .wrong
  | block {body k a stk m} : Step (.stmt (.block body) k a stk m) none (.stmt body (.block k) a stk m)
  | loop {body k a stk m} : Step (.stmt (.loop body) k a stk m) none (.stmt body (.loop body k) a stk m)
  /-- `exit n` leaves the `n + 1` innermost `block`s and `loop`s, freeing
  the slot instances of the scopes it leaves. -/
  | exit {n k a stk m bs k'} : k.exitOut n = some (bs, k') →
      Step (.stmt (.exit n) k a stk m) none (.stmt .skip k' a stk (m.freeAll bs))
  /-- Entering a scope allocates new instances of its slots (C11 6.2.4p6). -/
  | scope {ss body k a stk m σ' m' bs} : AllocSlots a.fn.slots (a.fn.tables.declTy a.unit) a.slots m ss σ' m' bs →
      Step (.stmt (.scope ss body) k a stk m) none (.stmt body (.scope bs k) { a with slots := σ' } stk m')
  /-- A scope whose slots cannot be placed (explicit restriction, as
  `C.Step.blockUB`). -/
  | scopeUB {ss body k a stk m} : (∀ s ∈ ss, (slotDecl a.fn.slots s).isSome) →
      (¬ ∃ σ' m' bs, AllocSlots a.fn.slots (a.fn.tables.declTy a.unit) a.slots m ss σ' m' bs) →
      Step (.stmt (.scope ss body) k a stk m) none .wrong
  /-- `return;` returns no value (`.void`, as `Cfg`'s `retVal` and the C
  semantics' `retNone`). -/
  | retNone {k a stk m} : Step (.stmt (.ret none) k a stk m) none (.ret .void k a stk m)
  | retSome {e k a stk m v} : e.2.eval (a.ctx us) a.temps = some v → Step (.stmt (.ret (some e)) k a stk m) none (.ret v k a stk m)
  | retSomeUB {e k a stk m} : e.2.eval (a.ctx us) a.temps = none → Step (.stmt (.ret (some e)) k a stk m) none .wrong
  -- Jumps (`C.Step.labelS`, `switchV`, `gotoLeave`, `gotoS`, and their undefined cases).
  | labelS {l s k a stk m} : Step (.stmt (.label l s) k a stk m) none (.stmt s k a stk m)
  | caseS {l lo hi s k a stk m} : Step (.stmt (.case l lo hi s) k a stk m) none (.stmt s k a stk m)
  | dfltS {l s k a stk m} : Step (.stmt (.dflt l s) k a stk m) none (.stmt s k a stk m)
  /-- A `switch` on the integer `n` jumps to the `case` label whose range
  holds it, or else the `default` label (`selectCase`), entering the
  scopes on the way inside the body, which `exit 0` leaves. -/
  | switchV {w s} {e : Expr (.int w s)} {body k a stk m n fs t a' m' k'} :
      e.eval (a.ctx us) a.temps = some (.int n) → selectCase n body = some (fs, t) →
      Enter a m fs (.block k) a' m' k' → Step (.stmt (.switch e body) k a stk m) none (.stmt t k' a' stk m')
  /-- No label matches: none of the body runs. -/
  | switchSkip {w s} {e : Expr (.int w s)} {body k a stk m n} :
      e.eval (a.ctx us) a.temps = some (.int n) → selectCase n body = none →
      Step (.stmt (.switch e body) k a stk m) none (.stmt .skip k a stk m)
  /-- Entering scopes whose slots cannot be placed (explicit restriction). -/
  | switchEnterUB {w s} {e : Expr (.int w s)} {body k a stk m n fs t} :
      e.eval (a.ctx us) a.temps = some (.int n) → selectCase n body = some (fs, t) → PathSized a fs →
      (¬ ∃ a' m' k', Enter a m fs (.block k) a' m' k') → Step (.stmt (.switch e body) k a stk m) none .wrong
  /-- A `switch` on what is not an integer (an indeterminate value, or no
  value) is undefined (`C.Step.switchUB`). -/
  | switchUB {w s} {e : Expr (.int w s)} {body k a stk m} : (∀ n, e.eval (a.ctx us) a.temps ≠ some (.int n)) →
      Step (.stmt (.switch e body) k a stk m) none .wrong
  /-- `goto l` first frees the instances of the scopes it leaves (those
  of `k` the kept part of the path does not have), innermost first. -/
  | gotoLeave {l path k a stk m fs t k₁ rest} : seek (.label l) a.fn.body = some (fs, t) →
      keptPart a k.scopes fs k.base = (k₁, rest) → (∃ b ∈ k.scopes, b ∉ k₁.scopes) →
      Step (.stmt (.goto l path) k a stk m) none
        (.stmt (.goto l path) k₁ a stk (m.freeAll (k.scopes.filter (· ∉ k₁.scopes))))
  /-- A `goto l` that leaves no scope enters the rest of the path. -/
  | gotoS {l path k a stk m fs t k₁ rest a' m' k'} : seek (.label l) a.fn.body = some (fs, t) →
      keptPart a k.scopes fs k.base = (k₁, rest) → (∀ b ∈ k.scopes, b ∈ k₁.scopes) →
      Enter a m rest k₁ a' m' k' → Step (.stmt (.goto l path) k a stk m) none (.stmt t k' a' stk m')
  | gotoUB {l path k a stk m fs t k₁ rest} : seek (.label l) a.fn.body = some (fs, t) →
      keptPart a k.scopes fs k.base = (k₁, rest) → (∀ b ∈ k.scopes, b ∈ k₁.scopes) → PathSized a rest →
      (¬ ∃ a' m' k', Enter a m rest k₁ a' m' k') → Step (.stmt (.goto l path) k a stk m) none .wrong
  /-- A trap (`C.Step.trap`). -/
  | trap {k a stk m} : Step (.stmt .trap k a stk m) none .trapped
  -- Variable length arrays and `alloca` (milestone 9, docs/design/VLA.md
  -- section 4.1: `C.Step.vlaAllocV`, `vlaAllocUB`, `vlaFreeS`, `vlaExitS`,
  -- `alloca`, `allocaUB`).
  /-- The lifetime of a dynamic slot's new instance begins (C11 6.2.4p7,
  `C.Step.vlaAllocV`): a block of `vlaBytes n` bytes at 16, indeterminate,
  `object true`, of the declared type the slot's template instantiated
  with the evaluated dimensions gives (`dynSnap`; ruling Q-D; C's
  `vlaTy` where the tables and unit are the C unit's and the dimensions
  the saved bounds of every hole the template has, `DynDecl`), `n` its
  exact size (`allocDyn`), which the activation now gives to `s`. -/
  | dynAlloc {s n dims k a stk m sz d ds t} : n.eval (a.ctx us) a.temps = some (.int sz) → dynDecl a.fn.dyns s = some d →
      evalDims (Expr.eval (a.ctx us) a.temps) dims = some ds → dynSnap a.fn.tables d.type ds sz = some t →
      (∃ pl, Mem.Consistent (allocDyn m sz (.object true) (a.fn.tables.declTy a.unit t)).1 pl) →
      Step (.stmt (.dynAlloc s n dims) k a stk m) none
        (.stmt .skip k { a with slots := a.slots.bind s (allocDyn m sz (.object true) (a.fn.tables.declTy a.unit t)).2 } stk
          (allocDyn m sz (.object true) (a.fn.tables.declTy a.unit t)).1)
  /-- An undefined dynamic allocation of a declared slot (as
  `C.Step.vlaAllocUB`, but the IR's own checks: C's asks `VlaSizeKnown`,
  so where C's exact size is unknown its allocation is stuck): the size
  or a dimension evaluates to no value or to one that is not an integer
  (an indeterminate value), the dimensions do not instantiate the
  template to a type of exactly that size, or no placement can hold the
  block (explicit
  restriction, docs/C-SEMANTICS.md, *Restrictions*, 1 (a)). The
  declaration comes first: an undeclared slot has no step, whatever the
  size. -/
  | dynAllocUB {s n dims k a stk m d} : dynDecl a.fn.dyns s = some d →
      (¬ ∃ sz ds t, n.eval (a.ctx us) a.temps = some (.int sz) ∧
        evalDims (Expr.eval (a.ctx us) a.temps) dims = some ds ∧ dynSnap a.fn.tables d.type ds sz = some t ∧
        ∃ pl, Mem.Consistent (allocDyn m sz (.object true) (a.fn.tables.declTy a.unit t)).1 pl) →
      Step (.stmt (.dynAlloc s n dims) k a stk m) none .wrong
  /-- The end of the dynamic slots' current instances, in order (C11
  6.2.4p7, `C.Step.vlaFreeS`). -/
  | dynFree {ss k a stk m bs} : ss.mapM a.slots = some bs →
      Step (.stmt (.dynFree ss) k a stk m) none (.stmt .skip k a stk (m.freeAll bs))
  /-- A jump out of the scope of the dynamic slots `ss` (`C.Step.vlaExitS`):
  their instances, live objects, become the innermost scope of the
  continuation, so that `j` frees them as it frees the scopes it leaves
  (`exit`, `goto` first; `ret` after evaluating its value, `retInternal`,
  `retOut`). -/
  | dynExit {ss j k a stk m bs} : ss.mapM a.slots = some bs → (∀ b ∈ bs, m.isLiveObject b) →
      Step (.stmt (.dynExit ss j) k a stk m) none (.stmt j (.scope bs k) a stk m)
  /-- `x := __builtin_alloca(n)` (`C.Step.alloca`): a new writable block
  of `vlaBytes n` bytes at 16 (`allocDyn`, `allocDyn_alloca`), its
  pointer in `x`, added at the end of the parameters' scope
  (`Cont.addBase`): it outlives every inner scope and dies with the
  outermost frame (at a return or the fall off the end), after the
  inner scopes' instances, the older `alloca` blocks before it. -/
  | alloca {x n k a stk m sz} : n.eval (a.ctx us) a.temps = some (.int sz) →
      (∃ pl, Mem.Consistent (allocDyn m sz (.object true)).1 pl) →
      Step (.stmt (.alloca x n) k a stk m) none
        (.stmt .skip (k.addBase (allocDyn m sz (.object true)).2)
          { a with temps := a.temps.set ⟨_, x⟩ (.ptr (.blk (allocDyn m sz (.object true)).2 0 .whole)) } stk
          (allocDyn m sz (.object true)).1)
  /-- An undefined `alloca` (`C.Step.allocaUB`): the size is not an
  integer, or no placement can hold the block. -/
  | allocaUB {x n k a stk m} :
      (¬ ∃ sz, n.eval (a.ctx us) a.temps = some (.int sz) ∧ ∃ pl, Mem.Consistent (allocDyn m sz (.object true)).1 pl) →
      Step (.stmt (.alloca x n) k a stk m) none .wrong
  -- Returns (`C.Step.retInternal`, `retIndetUB`, `retOut`, `retOutUB`). A return frees the
  -- scopes' blocks, then the result objects of `callMem` that no `endFull` freed (`Act.tmps`,
  -- oldest first). Lowered code returns with none pending.
  | retInternal {v k a dst k' a' stk m} : ¬ v.Indet →
      Step (.ret v k a (.internal dst k' a' :: stk) m) none
        (.stmt .skip k' (a'.setDst dst v) stk (m.freeAll (k.scopes ++ a.tmps)))
  | retIndetUB {v k a dst k' a' stk m} : v.Indet → Step (.ret v k a (.internal dst k' a' :: stk) m) none .wrong
  | retOut {v k a stk m m₁ r m₃ m₄ s} : (∀ dst k' a' stk', stk ≠ .internal dst k' a' :: stk') →
      Cfg.RetPrep a.fn.resBytes a.fn.sig.ret m v m₁ r → (m₁.freeAll (k.scopes ++ a.tmps)).ExposeClosure [v] m₃ → m₃.RevealShared m₄ → m₄.SnapOK s →
      Step (.ret v k a stk m) (some (.retOut r s)) (.wait (recordEv stk (.retOut r (C.Snapshot.restrict s m₄.sharedMask))) m₄.recordRet)
  | retOutRefused {v k a stk m f m₁ r m₃} : (∀ dst k' a' stk', stk ≠ .internal dst k' a' :: stk') →
      Cfg.RetPrep a.fn.resBytes a.fn.sig.ret (m.withAddrs f) v m₁ r → (m₁.freeAll (k.scopes ++ a.tmps)).ExposeClosure [v] m₃ →
      (¬ ∃ m₁ r m₃ m₄, Cfg.RetPrep a.fn.resBytes a.fn.sig.ret m v m₁ r ∧ (m₁.freeAll (k.scopes ++ a.tmps)).ExposeClosure [v] m₃ ∧
        m₃.RevealShared m₄) → Step (.ret v k a stk m) none .refused
  | retOutUB {v k a stk m} : (∀ dst k' a' stk', stk ≠ .internal dst k' a' :: stk') →
      (¬ ∃ f m₁ r, Cfg.RetPrep a.fn.resBytes a.fn.sig.ret (m.withAddrs f) v m₁ r) → Step (.ret v k a stk m) none .wrong
  -- The environment (`C.Step.extRet`, `callIn`, `callInUB`, `exit`, `abort`, `envIdle`,
  -- `envStep`, `envBad`).
  | extRet {f args hist rt dst k a stk m r ops m₁ m₂ v} : m.EnvOps (E.area log) ops m₁ →
      Cfg.OfAbiRet m₁ rt r m₂ v → ¬ RetBreach log m₁ →
      Step (.wait (.pending f args hist rt dst k a :: stk) m) (some (.extRet r ops)) (.stmt .skip k (a.setDst dst v) stk m₂.popView)
  | callIn {stk m f args ops lo w u fn m₁ m₂ vs σ' m₃ bs} : ContractOK E log m₁ stk (.callIn f args ops lo w) →
      CallInTarget us m₁ f u fn → m.EnvOps (E.area log) ops m₁ → Cfg.OfAbiList m₁ fn.abiParams args m₂ vs →
      BindParams fn.slots (fn.tables.declTy u) (fun _ => none) m₂ fn.params (fn.slotArgs vs) σ' m₃ bs → ¬ m₁.EnvMeets lo w →
      Step (.wait stk m) (some (.callIn f args ops lo w))
        (.stmt fn.body (.scope bs .stop) { Act.start u fn vs with slots := σ' } (recordEv stk (.callIn f args ops lo w)) m₃)
  | callInUB {stk m f args ops lo w u fn m₁ m₂ vs} : ContractOK E log m₁ stk (.callIn f args ops lo w) →
      CallInTarget us m₁ f u fn → m.EnvOps (E.area log) ops m₁ → Cfg.OfAbiList m₁ fn.abiParams args m₂ vs →
      (¬ ∃ σ' m₃ bs, BindParams fn.slots (fn.tables.declTy u) (fun _ => none) m₂ fn.params (fn.slotArgs vs) σ' m₃ bs) → ¬ m₁.EnvMeets lo w →
      Step (.wait stk m) (some (.callIn f args ops lo w)) .wrong
  | exit_ {stk m s ops m₁} : ContractOK E log m stk (.exit s ops) → m.EnvOps (E.area log) ops m₁ →
      Step (.wait stk m) (some (.exit s ops)) .halted
  | abort {stk m ops m₁} : ContractOK E log m stk (.abort ops) → m.EnvOps (E.area log) ops m₁ →
      Step (.wait stk m) (some (.abort ops)) .halted
  /-- During an external call, the environment computes without
  interacting, whatever the call's contract says (`C.Step.envIdle`). -/
  | envIdle {f args hist rt dst k a stk m} :
      Step (.wait (.pending f args hist rt dst k a :: stk) m) none (.wait (.pending f args hist rt dst k a :: stk) m)
  /-- During an external call, the environment makes operations and keeps
  control; the call stays pending (`C.Step.envStep`, which also checks
  the call's contract, its `allowed` clause at the call's edition). -/
  | envStep {f args hist rt dst k a stk m ops m₁} : m.EnvOps (E.area log) ops m₁ →
      Step (.wait (.pending f args hist rt dst k a :: stk) m) (some (.envStep ops))
        (.wait (.pending f args (hist ++ [.envStep ops]) rt dst k a :: stk) m₁)
  | envBad {stk m ev} : EnvViolation us E log stk m ev → Step (.wait stk m) (some ev) .envWrong

/-! The returns of an activation with no pending result object
(`Act.tmps` empty), which free the scopes' blocks alone. -/

variable {us E log}

theorem Step.retInternal_nil {v k a dst k' a' stk m} (htm : a.tmps = []) (hv : ¬ v.Indet) :
    Step us E log (.ret v k a (.internal dst k' a' :: stk) m) none
      (.stmt .skip k' (a'.setDst dst v) stk (m.freeAll k.scopes)) := by
  have h := Step.retInternal (us := us) (E := E) (log := log) (k := k) (a := a) (dst := dst) (k' := k') (a' := a')
    (stk := stk) (m := m) hv
  rwa [htm, List.append_nil] at h

theorem Step.retOut_nil {v k a stk m m₁ r m₃ m₄ s} (htm : a.tmps = [])
    (hn : ∀ dst k' a' stk', stk ≠ .internal dst k' a' :: stk') (hr : Cfg.RetPrep a.fn.resBytes a.fn.sig.ret m v m₁ r)
    (hx : (m₁.freeAll k.scopes).ExposeClosure [v] m₃) (hrs : m₃.RevealShared m₄) (hs : m₄.SnapOK s) :
    Step us E log (.ret v k a stk m) (some (.retOut r s))
      (.wait (recordEv stk (.retOut r (C.Snapshot.restrict s m₄.sharedMask))) m₄.recordRet) :=
  .retOut hn hr (by rw [htm, List.append_nil]; exact hx) hrs hs

theorem Step.retOutRefused_nil {v k a stk m f m₁ r m₃} (htm : a.tmps = [])
    (hn : ∀ dst k' a' stk', stk ≠ .internal dst k' a' :: stk')
    (hr : Cfg.RetPrep a.fn.resBytes a.fn.sig.ret (m.withAddrs f) v m₁ r)
    (hx : (m₁.freeAll k.scopes).ExposeClosure [v] m₃)
    (hno : ¬ ∃ m₁ r m₃ m₄, Cfg.RetPrep a.fn.resBytes a.fn.sig.ret m v m₁ r ∧ (m₁.freeAll k.scopes).ExposeClosure [v] m₃ ∧
      m₃.RevealShared m₄) : Step us E log (.ret v k a stk m) none .refused :=
  .retOutRefused hn hr (by rw [htm, List.append_nil]; exact hx) (by rw [htm, List.append_nil]; exact hno)

end Semantics

/-- **The open semantics of linked `Lc` units** `us`, in
an environment specified by `E` (the shape of `C.openLTS`): a state and
the trace so far, which the contracts see, each step extending the trace
with its event; quiescent, and allowed to stop, when the environment has
control and no external call is pending; a terminated process is final
too. -/
def lts (us : List Unit) (E : EnvSpec) : LTS (State × List Event) Event where
  step := fun c l c' => Lc.Step us E c.2 c.1 l c'.1 ∧ c'.2 = c.2 ++ l.toList
  final := fun c => match c.1 with | .wait [] _ => True | .halted => True | _ => False
  ub := fun c => match c.1 with | .wrong => True | _ => False
  envBad := fun c => match c.1 with | .envWrong => True | _ => False
  trap := fun c => match c.1 with | .trapped => True | _ => False
  fault := fun c => match c.1 with | .refused => True | _ => False

end VerifiedCC.IR.Lc
