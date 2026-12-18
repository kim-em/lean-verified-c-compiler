/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCCSpec.Sem.Progress

/-!
# Function specifications: `CallInTotal` and `CImplements` (milestone 14, #239)

The C-level statements a user proves about linked units (PLAN.md,
milestone 14, *First exit: the C-level part*; docs/design/IMAGE-CHECK.md,
section 3, which fixes their shapes for `CImplements.toImage`, #240).
They are statements about the open semantics `openLTS` of the units in
an environment `E`, and mention no image: a proof of them is a proof
about the units' ASTs, which the C semantics gives their meaning.

* `CallInTotal`: total correctness of one call into the units from a
  waiting configuration. No execution of the call reaches undefined
  behaviour or a stuck state, a matching `retOut` meets the
  specification's `post`, a process end (`exit`, `abort`) or a trap meets
  its `ends` or `trap`, and, under the environment-progress premise
  (`Sem.InfExec.Progress`), the call does not diverge. The safety parts
  need no progress premise. A contract violation by the environment
  (`envBad`) is excused: the state `envWrong` has no step and is neither
  undefined behaviour nor stuck.
* `CImplementsFrom units E Inv sym spec`: every admitted call to `sym`
  from a waiting configuration that satisfies the private-state
  invariant `Inv` is `CallInTotal`, and keeps `Inv` (`KeepsInv`) at each
  point where it yields to the environment with a callback admissible
  and at its return. `CImplements` is the form with only the baseline
  invariant `Mem.EnvClosed`, which the semantics itself keeps.
* `StartupEstablishes`: source startup establishes `Inv`.

**The invocation.** A call in pushes no source frame: the callee runs on
the waiting stack, and its `retOut` returns to it. So the invocation is
delimited on the trace, by the nesting of `callIn` and `retOut` events
(`invDepth`): its trace is the events after the entry `callIn` up to the
`retOut` that closes it, with nested callbacks, into the same symbol
too, inside it. The entry `callIn`'s operations are environment activity
before the call (with nothing pending, the environment's top-level
activity is carried by its next call in): they are part of the entry
(`CallEntry`), not of the invocation's trace.

**What the specification sees.** The entry: the trace before the call,
the arguments as the environment passed them (ABI values), the
operations of the `callIn`, and the memory of the waiting state before
them. After a return, the result and the memory of the state the
`retOut` reaches. Memory is given as the contracts see it
(`Mem.envView`): the whole source memory but the definitions external
calls bound, private blocks included, until the shared projection of
memory-aware contracts (#237) replaces it for both. A specification of
source-only facts (block identity, provenance, definedness, private
blocks) is about the source execution, not about bytes of an image.

**Admission.** `CImplementsFrom` assumes that the environment's contract
admits the call (`ContractOK`, the check the `callIn` steps make), the
specification's precondition, and the scalar admission condition
(`CallAdmits`: every decoding of the arguments binds the parameter list,
so the call is no `callInUB`). It quantifies over every waiting
configuration whose stack has no internal frame on top (`CallerStack`)
and that satisfies `Inv`, not only over reachable ones: reachability
enters through `StartupEstablishes` and the preservation `KeepsInv`
gives. A function that reads or writes memory therefore needs a real
`Inv` describing it; even one that does not needs the baseline
`Mem.EnvClosed` (`CImplements`), since its return shares what its
result reaches.

There is no source configuration parameter (default visibility, no
attribute overrides): the linked program `srcOf` takes none, and the
symbol attributes are in the units' ASTs, which `Linked.WF` checks.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.Sem

/-- **The open invocations after a trace**, counted from `d`: each
`callIn` opens one, each `retOut` closes the innermost open one. `none`
once a `retOut` closes the invocation the count started inside. -/
def invDepth : Nat → List Event → Option Nat
  | d, [] => some d
  | d, .callIn .. :: t => invDepth (d + 1) t
  | 0, .retOut _ :: _ => none
  | d + 1, .retOut _ :: t => invDepth d t
  | d, _ :: t => invDepth d t

/-- The trace `t`, after an entry `callIn`, is still inside that
invocation: no `retOut` in it closes the entry. -/
def InCall (t : List Event) : Prop := invDepth 0 t ≠ none

/-- The number of frames of a state's stack: a pending external call or
`asm` block is the frame at its depth (`Sem.InfExec.Progress`). The
emitted events of a multi-event step do not change it. -/
def State.depth : State → Nat
  | .stmt _ _ _ stk _ | .expr _ _ _ _ stk _ | .ret _ _ _ stk _ | .wait stk _ => stk.length
  | .emit _ s => s.depth
  | .wrong | .envWrong | .halted | .trapped => 0

/-- The environment has control: one of its turns. -/
def State.IsWait : State → Prop
  | .wait .. => True
  | _ => False

/-- **A call attempt**: the trace before it (`log`), the arguments
(`args`) and operations (`ops`) of its `callIn`, and the memory of the
waiting state before those operations (`mem`). The memory after the
operations is not part of it: the operations determine its bytes, but
not every choice of the source (which addresses a read reveals), so an
entry stated after them could not name the one the execution made. -/
structure CallEntry where
  log : List Event
  args : List AbiVal
  ops : List EnvOp
  mem : Mem

/-- **A function specification.** -/
structure CallSpec where
  /-- The precondition on the entry. -/
  pre : CallEntry → Prop
  /-- After a return: the entry, the result, the memory after the
  matching `retOut`, and the invocation's trace (the events after the
  entry `callIn`, through that `retOut`). -/
  post : CallEntry → Option AbiVal → Mem → List Event → Prop
  /-- A permitted process end during the call (`exit`, `abort`): the
  entry and the invocation's trace, which ends with that event. -/
  ends : CallEntry → List Event → Prop
  /-- A permitted trap during the call (`Beh.trap`: `__builtin_trap()`,
  or an `asm` block's trap its contract allows): the entry and the
  invocation's trace up to it. -/
  trap : CallEntry → List Event → Prop

/-- The symbol `sym`'s block is at `fa` in `m`: a call in at `fa` calls
it (the blocks of the symbols are the first, in `L.syms` order,
`InitMem.blocks`). -/
def SymAddr (L : Linked) (m : Mem) (sym : Sym) (fa : Nat) : Prop :=
  ∃ b blk, L.syms[b]? = some sym ∧ m.blocks b = some blk ∧ blk.addr = some fa

/-- **The scalar admission condition** of a call in at `fa` from memory
`m`: every successful decoding of the arguments after the operations
binds the whole parameter list, so the call is not undefined
(`Step.callInUB`). The binding depends on the whole source memory,
private blocks included, which a contract does not see. -/
def CallAdmits (L : Linked) (E : EnvSpec) (m : Mem) (fa : Nat) (args : List AbiVal) (ops : List EnvOp) : Prop :=
  ∀ u d body m₁ m₂ vs, CallInTarget L m fa u d body → m.EnvOps E.imageArea ops m₁ →
    OfAbiList L.target (L.comps u) (L.enums u) m₁ (body.params.toList.map (·.incoming.ty.nonAtomic)) args m₂ vs →
    ∃ a' m₃ bs, BindParams L (Act.start u d body) m₂ body.params.toList vs a' m₃ bs

/-- A waiting stack the environment can be at: no internal frame on top
(the frames a waiting state reaches are pending external calls and `asm`
blocks; with none, the environment is the top-level caller). -/
def CallerStack : List Frame → Prop
  | .internal .. :: _ => False
  | _ => True

/-- **Total correctness of one call in**, at `fa` with `args` and `ops`,
from the waiting configuration `(.wait stk m, log)`, for the
specification `spec` (module documentation). The trace `t` in each field
is the invocation's: the events after the entry `callIn`. -/
structure CallInTotal (L : Linked) (E : EnvSpec) (spec : CallSpec) (stk : List Frame) (m : Mem) (log : List Event)
    (fa : Nat) (args : List AbiVal) (ops : List EnvOp) : Prop where
  /-- No execution of the call reaches undefined behaviour, the entry
  (`callInUB`) included, with no progress premise: also not one that
  stops inside a callback that never returns, or while the environment
  idles. -/
  safe : ∀ t c, Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops :: t) c → InCall t → ¬ (openLTS L E).ub c
  /-- No execution of the call reaches a stuck state. -/
  noStuck : ∀ t c, Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops :: t) c → InCall t →
    ¬ (openLTS L E).Stuck c
  /-- A return of the call meets `post`, with the memory of the waiting
  state it reaches. -/
  ret : ∀ t r c stk' m', Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops :: t ++ [.retOut r]) c →
    invDepth 0 t = some 0 → c.1 = .wait stk' m' → spec.post ⟨log, args, ops, m.envView⟩ r m'.envView (t ++ [.retOut r])
  /-- A process end during the call meets `ends`. -/
  halt : ∀ t c, Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops :: t) c → InCall t → c.1 = .halted →
    spec.ends ⟨log, args, ops, m.envView⟩ t
  /-- A trap during the call meets `trap`. -/
  trap : ∀ t c, Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops :: t) c → InCall t → c.1 = .trapped →
    spec.trap ⟨log, args, ops, m.envView⟩ t
  /-- **No divergence**, under the environment-progress premise: no
  infinite execution after the entry stays inside the call while the
  environment makes progress (`Sem.InfExec.Progress`). An execution in
  which the environment never makes progress, looping for ever on its
  own turn (`envIdle`, `envStep`, `asmIdle`) or calling back for ever,
  fails the premise: it is excused, not the units' fault. A callback
  that never returns is the units' divergence, which this rules out. -/
  total : ∀ c₁, Star (openLTS L E) (.wait stk m, log) [.callIn fa args ops] c₁ → ∀ x : InfExec (openLTS L E) c₁,
    (∀ k, InCall (x.traceUpTo k)) → ¬ x.Progress (·.1.depth) (·.1.IsWait)

/-- An event that passes control to the environment with a callback
admissible: an external call, or an `asm` block that may touch memory
(`asmMemory`, the only kind whose contract may call back, `asmRespOK`). -/
def Yields : Event → Prop
  | .extCall .. => True
  | .asm info _ => asmMemory info = true
  | _ => False

/-- **The call keeps the invariant `Inv`**: at every point inside the
invocation where control passes to the environment with a callback
admissible (`Yields`; the calls nested callbacks make included), so a
callback that enters then starts from `Inv`, and after the matching
`retOut`. -/
structure KeepsInv (L : Linked) (E : EnvSpec) (Inv : Mem → Prop) (stk : List Frame) (m : Mem) (log : List Event)
    (fa : Nat) (args : List AbiVal) (ops : List EnvOp) : Prop where
  yield : ∀ t ev c stk' m', Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops :: t ++ [ev]) c → InCall t →
    Yields ev → c.1 = .wait stk' m' → Inv m'
  ret : ∀ t r c stk' m', Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops :: t ++ [.retOut r]) c →
    invDepth 0 t = some 0 → c.1 = .wait stk' m' → Inv m'

/-- **The units implement `spec` for `sym` in `E`, relative to the
invariant `Inv`**: every call in to `sym` from a waiting configuration
whose stack has no internal frame on top and whose memory after the
call's operations satisfies `Inv`, admitted by the environment's
contract (`ContractOK`, the same check the `callIn` steps of `openLTS`
make, so the specification assumes nothing of the caller that the
contract does not grant), satisfying `spec.pre` and the scalar admission
condition, is totally correct (`CallInTotal`) and keeps `Inv`
(`KeepsInv`). The configurations are any such, not only reachable ones
(module documentation). -/
def CImplementsFrom (L : Linked) (E : EnvSpec) (Inv : Mem → Prop) (sym : Sym) (spec : CallSpec) : Prop :=
  ∀ stk m log fa args ops, CallerStack stk → (∀ m₁, m.EnvOps E.imageArea ops m₁ → Inv m₁) → SymAddr L m sym fa →
    ContractOK E log stk (.callIn fa args ops) → spec.pre ⟨log, args, ops, m.envView⟩ → CallAdmits L E m fa args ops →
    CallInTotal L E spec stk m log fa args ops ∧ KeepsInv L E Inv stk m log fa args ops

/-- **The baseline invariant**: every block the environment can reach
(`Mem.Reachable` with no roots: an exposed block, or one a pointer in a
shared block points to) is shared with it. A return to the environment
shares what the result reaches (`Step.retOut`, `ExposeClosure`), and
sharing a block needs a placement for it (`Share`), which an arbitrary
memory need not allow; where the environment can already reach only
shared blocks, nothing is left to share. The semantics establishes it at
startup and keeps it at every waiting state where a callback is
admissible. -/
def Mem.EnvClosed (m : Mem) : Prop :=
  ∀ b blk, Mem.Reachable m [] b → m.blocks b = some blk → blk.shared = true

/-- **The units implement `spec` for `sym` in `E`**: `CImplementsFrom`
with the baseline invariant `Mem.EnvClosed` only. With no invariant at
all, almost no function would be provable: in an arbitrary memory its
return (`Step.retOut`) may have no `ExposeClosure`. `CImplementsFrom`
is for stronger invariants of the user's (a private `static` the
function reads). -/
def CImplements (L : Linked) (E : EnvSpec) (sym : Sym) (spec : CallSpec) : Prop :=
  CImplementsFrom L E Mem.EnvClosed sym spec

/-- **Source startup establishes `Inv`**: every startup memory of the
units (`InitMem`) whose static initialisers are defined (`StartupOK`)
satisfies it. -/
def StartupEstablishes (L : Linked) (Inv : Mem → Prop) : Prop :=
  ∀ m, InitMem L m → StartupOK L m → Inv m

end VerifiedCC.C
