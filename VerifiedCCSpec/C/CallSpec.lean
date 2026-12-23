/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCCSpec.C.MInv
import VerifiedCCSpec.Sem.Progress

/-!
# Function specifications: `CallInTotal` and `CImplements` (milestone 14, #239)

The C-level statements a user proves about linked units (the first exit
of milestone 14, #236; docs/design/IMAGE-CHECK.md, section 3, which
fixes their shapes for `CImplements.toImage`, #240).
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
  undefined behaviour nor stuck. So is the environment's placement
  fallback (`EnvPlaceStep`, `Step.envPlaceUB`: a response whose
  operations need a placement and have no outcome, explicit restriction
  1 (b), docs/C-SEMANTICS.md, *Restrictions*): `safe` assigns the
  placement failure of a response the contract admits to the
  environment; the units' own fallbacks (`Step.retOutShareUB`,
  `Step.asmS0PlaceUB`) are undefined behaviour the function must rule
  out.
* `CImplementsFrom units E Inv sym spec`: every admitted call to `sym`
  from a waiting configuration every outcome of whose call operations
  satisfies the memory invariant `Inv` is `CallInTotal`, and re-establishes `Inv` (`KeepsInv`)
  at each event inside the invocation that yields to the environment
  with a callback admissible (`Yields`, those of nested callbacks
  included, whether or not the contract lets the environment call back
  there) and at the invocation's own return; a nested callback's return
  is the callback's own specification's business. `CImplements` is the
  form with only the baseline invariant `Mem.EnvClosed`, which the
  semantics itself establishes at startup and keeps at every waiting
  state reachable from startup where a callback is admissible (proved in
  `VerifiedCC/Proof/CallSpec/EnvClosed.lean`).
* `StartupEstablishes`: source startup establishes `Inv`.

**The invocation.** A call in pushes no source frame: the callee runs on
the waiting stack, and its `retOut` returns to it. So the invocation is
delimited on the trace, by the nesting of `callIn` and `retOut` events
(`invDepth`): its trace is the events after the entry `callIn` up to the
`retOut` that closes it, with nested callbacks, into the same symbol
too, inside it. The entry `callIn`'s operations are environment activity
before the call (with nothing pending, the environment's top-level
activity is carried by its next event: when that is a call in, by its
operations; it may also be a process end, `exit` or `abort` with its
operations, where `E.topLevel` permits it):
a call in's operations are part of the entry
(`CallEntry`), not of the invocation's trace.

**What the specification sees.** The entry: the trace before the call,
the arguments as the environment passed them (ABI values), the
operations of the `callIn`, and the memory of the waiting state before
them. After a return, the result and the memory of the state the
`retOut` reaches. Memory is given as the contracts see it, the shared
view (`Mem.sharedView`, #237, as `Contract.allowed` and
`EnvSpec.topLevel` receive it): the live blocks that are shared and
have a revealed address (`Mem.shBlock?`), their defined integer bytes
(each byte with no integer value masked) and the `va_list` records of
those blocks (`SharedView.vaSlot`, `SharedView.vaLive`), by address,
with no block identifiers. So a specification relates arguments, result
and shared memory (#239). These are predicates over the source
projection: carrying one to an image needs a proved correspondence for
the observations it uses (a byte the source masks may hold any value in
the image), which is the image side's (docs/design/IMAGE-CHECK.md,
section 4). The direct memory views have no private block (no
descriptor and none of its bytes), but they and the trace can still
carry facts about private storage, which a specification may use: a
shared byte that is a fragment of a pointer to a private object with a
revealed address has a value, one byte of the pointer's numeric
representation (`Mem.intByte`); and an access to a private `volatile`
object is an event with its value. The boundary relation equates each
`retOut` snapshot of the trace with the target's data memory, but a
specification sees the history projected (`Mem.histView`, #699), each
snapshot restricted to the addresses its return shared (a shared byte
in it may still be a pointer fragment as above), with the layout
witnesses erased (`Event.eraseLog`, #789; `CallEntry.log`, `invView`). Facts that need
the raw memory (the contents of an unobserved private `static` the
function reads or keeps, one that no view, snapshot or event shows) are
`CImplementsFrom`'s invariant `Inv`, over the raw memory.

**Admission.** `CImplementsFrom` assumes that the environment's response
is permitted at some outcome of its operations (`ContractOK`, the check
the `callIn` steps make on the outcome they take), and, as
hypotheses of its own, the specification's precondition, the
admission condition (`CallAdmits`: for every covered eligible target,
every successful decoding of the arguments in every outcome of the
operations over `E.imageArea` binds the result slot, if any
(`BindRes`), and then the parameter list, so the call is no
`callInUB`) and `Inv`: the contract need not enforce them. The image
side establishes the admission checks separately (#241), and `Inv` by
its own argument through the environment's steps and entry operations
(docs/design/IMAGE-CHECK.md, the invariant-relative handoff). The
outcomes of `ContractOK` and `Inv` are those over the area after the
trace (`E.area log`, as the `callIn` steps take them); `SymAddr`'s and
`CallAdmits`'s are those over the image's area (`E.imageArea`), which
include them. A permitted outcome whose layout witness a live
announcement meets after the operations (`Mem.EnvMeets`) takes no
`callIn` rule: it is the environment's violation (`envBad`, by the
`.callIn` arm of `EnvViolation`) when the response meets `CallInShape`
in that outcome (at the target `SymAddr` gives: a covered definition,
`DefCovered`, and its incoming shapes, `inShapes`), which `CallInTotal`
excuses, and otherwise no step takes the event through it. It quantifies over every
waiting configuration whose top frame is no internal one (`CallerStack`)
and whose memory is well formed (`MInv`, which every state reachable
from startup has in a program whose units meet `UnitsAt`, `SInvAt.star`), and every memory after whose call operations satisfies `Inv` (every
outcome `EnvOps` permits over the area after the trace, `E.area log`), not only
over reachable ones: reachability enters through `StartupEstablishes`
and what `KeepsInv` re-establishes. A proof therefore needs the facts
about memory the function relies on, which may come from the
precondition (which sees the shared view, `Mem.sharedView`, of the
memory before the call's operations: the live shared revealed blocks,
their defined integer bytes and their `va_list` records; the entry's
operations take the waiting memory `m` to an
outcome `m₁` (`EnvOps`; with no operations, `m₁ = m`), decoding the
arguments takes `m₁` to `m₂` (`InArgs`, which may change it: a null
object-pointer argument bumps the ambiguity counter; a null function
pointer leaves it), and the parameters are
bound from `m₂` (`BindParams`)), from `Inv` (which may
describe shared blocks as well as private ones), or from both; even a
function that touches no memory, if it returns (`h` returning 7), needs
a way to discharge its return's sharing obligation for a result that
is no pointer, which the baseline `Mem.EnvClosed` gives where the
closure starts (`CImplements`; without it the
return may still succeed in some memories, as in `hMem2 privBlk`, and
fail in others), since its return shares what the environment reaches, its result included
(`Step.retOut`: the live blocks reachable from them, transitively, that
are still private, in the memory the return step closes over; a scalar
result that is no pointer to a block, a null pointer for one, exposes
nothing; an aggregate result, once its padding is chosen
(`PadStore`), exposes the live blocks its remaining pointer fragments
point to, `ToAbi.agg`; see `Step.retOutMem` for a result returned in
memory).

There is no separate visibility configuration parameter: the per-unit
profile is part of `Linked` (`srcOf` copies the units' ASTs and the
profiles their options select, and takes no configuration). The
statements are about one supplied `Linked` under `openLTS`, and take
no `Linked.WF` premise. A plain start (`openInit` over `srcOf`) is one
whose `Linked` meets the plain-link conditions (`Linked.WF`, with its
symbol-attribute guards `noFunAttrs` and `noObjAttrs`); a start through
`openInitA` carries one of the resolutions `Linked.Resolves` permits,
and an application to such starts needs the statements of the
`Linked` each carries.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.Sem

/-- **The open invocations after a trace**, counted from `d`, relative
to the invocation the trace is inside (not counting it): each `callIn`
opens one, each `retOut` closes the innermost open one. `none` once a
`retOut` closes the invocation the count started inside; so
`invDepth 0 []` is `some 0` right after the entry. -/
def invDepth : Nat → List Event → Option Nat
  | d, [] => some d
  | d, .callIn .. :: t => invDepth (d + 1) t
  | 0, .retOut .. :: _ => none
  | d + 1, .retOut .. :: t => invDepth d t
  | d, _ :: t => invDepth d t

/-- The trace `t`, after an entry `callIn`, is still inside that
invocation: no `retOut` in it closes the entry. -/
def InCall (t : List Event) : Prop := invDepth 0 t ≠ none

/-- The number of frames of a state's stack: at an environment turn of
positive depth whose stack is a waiting one (`CallerStack`, as at an
entry, and the semantics keeps it so), the frame at that depth is a
pending external call or `asm` block (`Sem.InfExec.Progress`); at depth
0 there is none. A state
with pending events (`.emit`) has the depth of the state after them; a
terminal state has depth 0. -/
def State.depth : State → Nat
  | .stmt _ _ _ stk _ | .expr _ _ _ _ stk _ | .ret _ _ _ stk _ | .wait stk _ => stk.length
  | .emit _ s => s.depth
  | .wrong | .envWrong | .halted | .trapped | .refused => 0

/-- The snapshot masks a state's memory has recorded (`Mem.retMasks`):
none for a state with no memory. -/
def State.retMasks : State → List (Nat → Prop)
  | .stmt _ _ _ _ m | .expr _ _ _ _ _ m | .ret _ _ _ _ m | .wait _ m => m.retMasks
  | .emit _ s => s.retMasks
  | .wrong | .envWrong | .halted | .trapped | .refused => []

/-- **The invocation's trace as a specification sees it**: the events `t`
after the entry `callIn` `ev` that followed `log`, in the projected
history (`histViewOf`, #699) with the masks `ms` of a memory reached
after them: each return's snapshot restricted to the addresses that
return shared. Projection keeps the length, so dropping the entry's part
leaves `t`'s. Its layout witnesses are erased (`Event.eraseLog`, #789),
as for the contracts (`ContractOK`): a specification does not see an
`extCall`'s `sp` or a `callIn`'s `top`. Address fields outside the
projected snapshots (a volatile access's, a pointer argument's) are
kept. -/
noncomputable def invView (ms : List (Nat → Prop)) (log : List Event) (ev : Event) (t : List Event) : List Event :=
  Event.eraseLog ((histViewOf ms (log ++ ev :: t)).drop (log.length + 1))

/-- The environment has control: one of its turns. -/
def State.IsWait : State → Prop
  | .wait .. => True
  | _ => False

/-- **A call attempt**: the trace before it (`log`, as the contracts
see it: the projected history, `Mem.histView`, with its layout witnesses
erased, `Event.eraseLog`), the arguments
(`args`) and operations (`ops`) of its `callIn`, and the memory of the
waiting state before those operations, as the contracts see it
(`mem`: the shared view, `Mem.sharedView`, of the waiting memory, #237:
no private block descriptor or byte, no block identifiers), and the
shared view when control last passed to the environment before the
call (`last`: `Mem.lastView` of the waiting memory, #699, as the
contracts receive it). The memory after the operations is not part of
it: the operations constrain it (`EnvOps` relates the raw waiting
memory, `extCalls` included, to every permitted outcome; `Inv` and
`CallAdmits` are about the raw memories) but need not determine it
uniquely
(which addresses a read reveals; in a memory `EnvOps` allows but
`MInv` does not, also which of two live shared blocks at an address a
write changes). The entry is one per attempt, before that
choice; the outcome the execution made is constrained by `Inv`, which
`CImplementsFrom` asks of every memory after the operations. -/
structure CallEntry where
  log : List Event
  args : List AbiVal
  ops : List EnvOp
  mem : SharedView
  last : SharedView

/-- **A function specification.** -/
structure CallSpec where
  /-- The precondition on the entry. -/
  pre : CallEntry → Prop
  /-- After a return: the entry, the result, the memory after the
  matching `retOut` as the contracts see it (the shared view,
  `Mem.sharedView`, of the waiting state the return reaches, after it
  has freed the callee's scopes and shared the live blocks the
  environment and the result reach, `Step.retOut`), and the
  invocation's trace (the
  events after the entry `callIn`, through that `retOut`). -/
  post : CallEntry → Option AbiVal → SharedView → List Event → Prop
  /-- A permitted process end during the call (`exit`, `abort`): the
  entry and the invocation's trace, which ends with that event. -/
  ends : CallEntry → List Event → Prop
  /-- A permitted trap during the call (`Beh.trap`: `__builtin_trap()`,
  or an `asm` block's trap its contract allows): the entry and the
  invocation's trace up to it. -/
  trap : CallEntry → List Event → Prop

/-- **A call in at `fa` from `m` with the operations `ops` calls `sym`**:
`sym` has one definition, in the units, and in every outcome `m₁` of
the operations (`Mem.EnvOps`; the `callIn` steps judge the target after
them, #487, so a read can make a callback a target, if it does so in every outcome)
it is a target at `fa` (`CallInTarget`: at least one live, shared block
at `fa` names it, and it is not variadic), and the only definition `CallInTarget` makes
eligible there. Operations with no outcome start no function; for them
only the definition clause constrains. It is a premise of
`CImplementsFrom`, not a step's check: `CallInTarget` selects the
candidates, and `Step.callIn` starts one when its entry premises hold;
its entry checks (coverage, the operations, decoding,
the contract) and their precedence are `Step.callIn`'s and
`EnvViolation`'s. In an arbitrary memory another function's
callable block may be at `fa` too; then `fa` is not `sym`'s address.
Several blocks of `sym`'s own at `fa`, or blocks there that are no call
target (dead, unshared), do not matter. The outcomes are those over the
image's area (`EnvSpec.imageArea`), which include every outcome over
the area after any trace (`EnvSpec.area`, which only adds the stack of
the calls in progress), so the premise covers the call in after any
trace. -/
def SymAddr (L : Linked) (E : EnvSpec) (m : Mem) (ops : List EnvOp) (sym : Sym) (fa : Nat) : Prop :=
  ∃ u d body, L.funDefs sym = [(u, d, body)] ∧ ∀ m₁, m.EnvOps E.imageArea ops m₁ →
    CallInTarget L m₁ fa u d body ∧
      ∀ u' d' body', CallInTarget L m₁ fa u' d' body' → u' = u ∧ d' = d ∧ body' = body

/-- **The admission condition** of a call in at `fa` from memory
`m`: for a definition in the ABI relation's domain (`DefCovered`; a call
in at an eligible `CallInTarget` that is not covered is
`callInUncovered`, which carries no arguments: the environment's
violation where its whole operation list has an outcome, `Mem.EnvOps`,
and the definition is an uncovered target in that outcome, or has a
violation, `Mem.EnvBadOps`, and it is an uncovered target in the memory
before the operations (`EnvViolation`); otherwise it has no step, as
for a list whose first disagreement is a read that does not match
memory), every
successful decoding of the arguments in the memory after the
operations (`m₁`, the memory `Step.callIn`, `Step.callInVol` and
`Step.callInUB` decode in; the placement fallback has no such outcome)
binds the result slot, if any (`BindRes`), and the
whole parameter list, which rules out the
`Step.callInUB` entry case (not undefined behaviour later in the
body). It is vacuous at a target `u d body` unless that target is a
`CallInTarget` at `fa` in an outcome `m₁` of the operations
(`Mem.EnvOps`; the target is judged after them, as the `callIn` steps
judge it, #487), `DefCovered` holds of it, and the arguments decode in `m₁`
(`InArgs`); it constrains such a target whether or not a call in is
taken there (the environment's contract may forbid it). `m₁` is the
memory `Step.callIn`, `Step.callInVol` and `Step.callInUB` decode in:
the outcome of the operations, which is `m` when they change nothing
(no operations, `EnvOps.nil`) and can differ from it. Decoding is the
`InArgs` derivation, which need not exist (a `_Bool` argument other
than 0 or 1, or a missing argument), and the operations can change what
binds (`p_admits_alloc` in `VerifiedCC/C/SemTestsCallSpec.lean`: a
recorded address no parameter block can take before the environment's
allocation is taken by that allocation, so the condition holds there
and fails with `m` in place of `m₁`). The binding depends on the whole
source memory, private blocks included, which the contract's response
check (`Contract.allowed`, `EnvSpec.topLevel`) does not see: it receives
only the shared views (`Mem.lastView`, `Mem.sharedView`). As for `SymAddr`, the outcomes
are those over the image's area, which include those over the area after
any trace (`EnvSpec.area`). -/
def CallAdmits (L : Linked) (E : EnvSpec) (m : Mem) (fa : Nat) (args : List AbiVal) (ops : List EnvOp) : Prop :=
  ∀ u d body m₁ m₂ vs dest, CallInTarget L m₁ fa u d body →
    DefCovered L.target (L.comps u) (L.enums u) d.type body = true → m.EnvOps E.imageArea ops m₁ →
    InArgs L m₁ u d body args m₂ vs dest →
    ∃ m₂' rs a' m₃ bs, BindRes L (Act.startIn u d body dest) m₂ dest m₂' rs ∧
      BindParams L (Act.startIn u d body dest) m₂' body.params.toList vs a' m₃ bs

/-- A waiting stack the environment can be at: its top frame, if any, is
no internal one (a waiting state's top frame is a pending external call
or an `asm` block, with internal frames below it allowed; with none, the
environment is the top-level caller). -/
def CallerStack : List Frame → Prop
  | .internal .. :: _ => False
  | _ => True

/-- **The environment's placement fallback** (`Step.envPlaceUB`;
explicit restriction 1 (b), docs/C-SEMANTICS.md, *Restrictions*): a
classifier of a step to undefined behaviour already taken, as
`CallInTotal.safe` uses it, not a transition rule. It holds of a step
from the waiting configuration `c₀`, `.wait stk m`, labelled with an
environment response `ev` whose operations `ops` (`envRespOps`) fail for
want of a placement (`Mem.EnvPlaceFail`) and have no outcome
(`Mem.EnvOps`); `Step.envPlaceUB` takes such a step only where the
contract also permits the response (`ContractOK`) and the response
passes its validation (`EnvRespOK`: for a call in, its target,
coverage, shape and decoding in `m`, `InArgsDecode`, which does not
look for a result object; for a return, its shape and
decoding as the pending call's result; for an environment step, a
pending call; nothing more for the other responses). The
environment caused it: `safe` assigns the placement failure of a
response the contract admits to the environment, and excuses it, as it
excuses `envWrong`; nothing after it needs excusing, since `.wrong` has
no step. The units' own fallbacks (`Step.retOutShareUB`,
`Step.asmS0PlaceUB`) are steps from computing states and are not
excused. `CallInTotal` meets it at a call's entry, though
`CImplementsFrom`'s permission premise, which needs an outcome of the
operations (#237), admits no such entry; within an admitted invocation,
the callback fixtures (#519) take it at the entry of a callback
attempted with a nonempty waiting stack (`ep_nested`). -/
def EnvPlaceStep (E : EnvSpec) (c₀ : State × List Event) (l : Option Event) : Prop :=
  ∃ stk m ev ops, c₀.1 = .wait stk m ∧ l = some ev ∧ envRespOps ev = some ops ∧
    m.EnvPlaceFail (E.area c₀.2) ops ∧ ¬ ∃ m₁, m.EnvOps (E.area c₀.2) ops m₁

/-- **Total correctness of one call in**, at `fa` with `args` and `ops`
and the layout witness `lo` and `top` (the stack's low end and the
call's stack top, `Event.callIn`),
from the waiting configuration `(.wait stk m, log)`, for the
specification `spec` (module documentation). The trace `t` in each field
is the invocation's: the events after the entry `callIn`. It is meant
for a `CallerStack` stack, which `CImplementsFrom` supplies: with an
internal frame on top, the callee could return into it (`retInternal`)
with no `retOut`, and that frame's later `retOut` would be taken for the
invocation's. -/
structure CallInTotal (L : Linked) (E : EnvSpec) (spec : CallSpec) (stk : List Frame) (m : Mem) (log : List Event)
    (fa : Nat) (args : List AbiVal) (ops : List EnvOp) (lo top : Nat) : Prop where
  /-- No step of an execution of the call reaches undefined behaviour,
  the entry (`callInUB`) included, with no progress premise: also not
  one that stops inside a callback that never returns, or while the
  environment idles. The one exception is the environment's placement
  fallback (`EnvPlaceStep`). The step from `c₀` with label `l` is the
  call's: its trace after the entry, `t'`, is inside the call. The units'
  placement refusal at a handover (`State.refused`: `Step.retOutRefused`,
  `CallStep.placeRefused`, `CallStep.placeMemRefused`) is admitted: a fault, neither undefined
  behaviour nor stuck (`Sem.LTS.Stuck`), so neither this field nor
  `noStuck` rules it out. -/
  safe : ∀ t c₀ l c, Star (openLTS L E) (.wait stk m, log) t c₀ → (openLTS L E).step c₀ l c →
    (∃ t', t ++ l.toList = .callIn fa args ops lo top :: t' ∧ InCall t') → (openLTS L E).ub c → EnvPlaceStep E c₀ l
  /-- No execution of the call reaches a stuck state. -/
  noStuck : ∀ t c, Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops lo top :: t) c → InCall t →
    ¬ (openLTS L E).Stuck c
  /-- A return of the call meets `post`, with the shared view
  (`Mem.sharedView`) of the entry's waiting memory and of the memory of
  the waiting state the return reaches. -/
  ret : ∀ t r sn c stk' m', Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops lo top :: t ++ [.retOut r sn]) c →
    invDepth 0 t = some 0 → c.1 = .wait stk' m' →
    spec.post ⟨Event.eraseLog (m.histView log), args, ops, m.sharedView, m.lastView⟩ r m'.sharedView
      (invView m'.retMasks log (.callIn fa args ops lo top) (t ++ [.retOut r sn]))
  /-- A process end during the call meets `ends`: the step `l` from `c₀`
  to it is the last, so the trace's projection takes the masks of `c₀`'s
  memory (a terminated state has none). -/
  halt : ∀ t c₀ l c, Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops lo top :: t) c₀ → (openLTS L E).step c₀ l c →
    InCall (t ++ l.toList) → c.1 = .halted →
    spec.ends ⟨Event.eraseLog (m.histView log), args, ops, m.sharedView, m.lastView⟩ (invView c₀.1.retMasks log (.callIn fa args ops lo top) (t ++ l.toList))
  /-- A trap during the call meets `trap`, as `halt` with the masks of the
  state before it. -/
  trap : ∀ t c₀ l c, Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops lo top :: t) c₀ → (openLTS L E).step c₀ l c →
    InCall (t ++ l.toList) → c.1 = .trapped →
    spec.trap ⟨Event.eraseLog (m.histView log), args, ops, m.sharedView, m.lastView⟩ (invView c₀.1.retMasks log (.callIn fa args ops lo top) (t ++ l.toList))
  /-- **No divergence**, under the environment-progress premise: no
  infinite execution after the entry stays inside the call while the
  environment makes progress (`Sem.InfExec.Progress`). An execution in
  which a pending operation of the environment never ends, taking turns
  for ever (`envIdle`, `envStep`, `asmIdle`, `asmStep`), or calling back
  for ever into the units with each callback returning to it, fails the
  premise: it is excused, not the units' fault. So does one in which a
  callback waits for ever in a deeper foreign operation that takes
  infinitely many turns. An unbounded nesting of foreign operations,
  each calling back once into a callback that starts a deeper one, has
  finitely many turns at each depth: it meets the premise, and this
  rules it out. A callback that
  never returns because the units compute for ever is the units'
  divergence, which this rules out. -/
  total : ∀ c₁, Star (openLTS L E) (.wait stk m, log) [.callIn fa args ops lo top] c₁ → ∀ x : InfExec (openLTS L E) c₁,
    (∀ k, InCall (x.traceUpTo k)) → ¬ x.Progress (·.1.depth) (·.1.IsWait)

/-- An event that passes control to the environment with a callback
admissible: an external call, or an `asm` block that may access memory
beyond its operands (`asmMemory`: a `"memory"` clobber, or a non-empty
basic `asm`; the only kind under which `asmRespOK` admits a call in),
whatever it actually accesses (`asm ("nop" ::: "memory")` yields). A
memory operand (`"+m"`) alone does not make one: an `asm` block
permitted to access only its operands, `asmMemory` false, is no such event,
and one with a memory operand and a `"memory"` clobber is. The
contract may still forbid every callback there. -/
def Yields : Event → Prop
  | .extCall .. => True
  | .asm info _ => asmMemory info = true
  | _ => False

/-- **The call re-establishes the invariant `Inv`**: `Inv` holds at every
point inside the invocation where control passes to the environment
with a callback admissible (`Yields`; the calls nested callbacks make
included), at the handoff, whether or not the contract lets the
environment call back there, and after the matching `retOut`. The
environment's operations after the handoff (`envStep`, `asmStep`, the
operations of the next `callIn`) may change memory, and may break `Inv`
and restore it. A callback's own `CImplementsFrom` assumes, among its
admission premises (the caller stack, `MInv`, `SymAddr`, `ContractOK`,
`spec.pre`, `CallAdmits`), that every outcome of its `callIn`'s
operations satisfies `Inv`; that premise is assumed there, not proved
here, and a callback that fails any of them is not covered. Like `CallInTotal`, it is meant for a
`CallerStack` stack. -/
structure KeepsInv (L : Linked) (E : EnvSpec) (Inv : Mem → Prop) (stk : List Frame) (m : Mem) (log : List Event)
    (fa : Nat) (args : List AbiVal) (ops : List EnvOp) (lo top : Nat) : Prop where
  yield : ∀ t ev c stk' m', Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops lo top :: t ++ [ev]) c → InCall t →
    Yields ev → c.1 = .wait stk' m' → Inv m'
  ret : ∀ t r sn c stk' m', Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops lo top :: t ++ [.retOut r sn]) c →
    invDepth 0 t = some 0 → c.1 = .wait stk' m' → Inv m'

/-- **The units implement `spec` for `sym` in `E`, relative to the
invariant `Inv`**: every call in to `sym`, whatever its layout witness
(`lo` and `top` of its `callIn`, which no contract sees and the
`CallEntry` does not carry; `CallEntry.log` is the trace before the
entry projected, `Mem.histView`, with its witnesses erased,
`Event.eraseLog`, and so is the invocation's trace that `post`, `ends`
and `trap` receive, `invView`), (`SymAddr`, judged in every
outcome of the call's operations, as `Step.callIn` judges the target) from a waiting
configuration whose top frame is no internal one, whose memory is
well formed (`MInv`), and every memory after
whose call operations (every outcome `EnvOps` permits over the area
after the trace, `E.area log`) satisfies `Inv`, whose response the environment's
contract permits at some such outcome (`ContractOK`, the same check the
`callIn` steps of `openLTS` make, on the shared view of the memory after
the operations), and that satisfies `spec.pre` and the admission
condition (hypotheses of their own, which the contract need not
enforce), is totally correct (`CallInTotal`) and re-establishes `Inv`
(`KeepsInv`). The permission is per outcome (#237): the operations may have
several outcomes (a `.read` that reveals an object at one of two
addresses), and a contract may permit only some. The conclusion speaks
of every execution, but one whose `callIn` step goes through an outcome
the contract does not permit can only be the environment's violation
(`Step.envBad`, to `envWrong`, which `CallInTotal` excuses): the
`callIn` rules check `ContractOK` on the outcome they take. So the
guarantee is about the executions through the permitted outcomes, and
holds as soon as one exists. A permitted outcome whose layout witness
a live announcement then meets (`Mem.EnvMeets`) leads to `envWrong`
when the response meets `CallInShape` there (at the target: a covered
definition, `DefCovered`, and its incoming shapes, `inShapes`; the
`.callIn` arm of `EnvViolation`), and otherwise starts no execution, so
the totality obligations about executions through it hold vacuously.
`Inv` and `CallAdmits` remain obligations
of every outcome. The configurations are any such, not only reachable ones
(module documentation). `MInv` is assumed as a uniform premise under which a return's snapshot always exists
(`Step.retOut`'s `Mem.SnapOK`, checked of the memory after the return
frees its scopes and shares the closure of what the environment and
the result reach: if two live shared
objects at one address hold different defined integer bytes there
(`intByte`), no snapshot exists and `Step.retOut` cannot fire, though
another return rule still can (a `_Noreturn` function's return steps to
`.wrong` by `Step.retNoreturnUB`), and a return with no other rule is
stuck; a conflict only in the callee's freed locals does not block it; every `MInv` memory has a snapshot,
`snapOK_snapOf`).
It holds of every state reachable from startup in a program whose units
meet `UnitsAt` (`SInvAt.star`), not of arbitrary memories. -/
def CImplementsFrom (L : Linked) (E : EnvSpec) (Inv : Mem → Prop) (sym : Sym) (spec : CallSpec) : Prop :=
  ∀ stk m log fa args ops lo top, CallerStack stk → MInv m → (∀ m₁, m.EnvOps (E.area log) ops m₁ → Inv m₁) →
    SymAddr L E m ops sym fa →
    (∃ m₁, m.EnvOps (E.area log) ops m₁ ∧ ContractOK L E log m₁ stk (.callIn fa args ops lo top)) →
    spec.pre ⟨Event.eraseLog (m.histView log), args, ops, m.sharedView, m.lastView⟩ → CallAdmits L E m fa args ops →
    CallInTotal L E spec stk m log fa args ops lo top ∧ KeepsInv L E Inv stk m log fa args ops lo top

/-- **The baseline invariant**: every block the environment can reach
(`Mem.Reachable` with no roots: an exposed block, or one a pointer in a
shared block points to) is shared with it. A return to the environment
converts the result to an ABI value (`ToAbiRet`, which exposes the
block a pointer result points to, if any: a null pointer has none),
frees the callee's scopes, then shares the live blocks the environment
and the result reach, transitively, that are still private
(`Step.retOut`, `ExposeClosure`; `Mem.Reachable` follows only live
blocks, and pointers stored whole in live shared ones), and sharing a block needs a placement
for it (`Share`), which an arbitrary memory need not allow. Where this
holds of the memory the closure starts from, nothing is left to share
for a result that is no pointer; for `return &x` of a private static
`x`, the conversion exposes `x`, so `x`, and what `x` points to, are left
to share. It can fail there even if it held at entry (the call may
expose a private block, as `Conv.ptrToInt` does, converting its
address to an integer type that is not `_Bool`, `(uintptr_t)&x`).
The semantics establishes it at startup and keeps it at every waiting
state reachable from startup where a callback is admissible
(`VerifiedCC/Proof/CallSpec/EnvClosed.lean`). -/
def Mem.EnvClosed (m : Mem) : Prop :=
  ∀ b blk, Mem.Reachable m [] b → m.blocks b = some blk → blk.shared = true

/-- Recording a return's mask keeps `EnvClosed`. -/
theorem Mem.EnvClosed.recordRet {m : Mem} (h : m.EnvClosed) : m.recordRet.EnvClosed := h

/-- Pushing or popping a view at a handoff keeps `EnvClosed`. -/
theorem Mem.EnvClosed.pushView {m : Mem} (h : m.EnvClosed) : m.pushView.EnvClosed := h

theorem Mem.EnvClosed.popView {m : Mem} (h : m.EnvClosed) : m.popView.EnvClosed := h

/-- **The units implement `spec` for `sym` in `E`**: `CImplementsFrom`
with the baseline invariant `Mem.EnvClosed` only. With no invariant at
all, almost no function would be provable: in an arbitrary memory its
return (`Step.retOut`) may have no `ExposeClosure`, and is then the
units' own resource fallback (`Step.retOutShareUB`), which `safe` does
not excuse. `CImplementsFrom`
is for invariants of the user's (the contents of an unobserved private `static`
the function reads, which the precondition cannot read from memory: its
view has no private bytes, module documentation). -/
def CImplements (L : Linked) (E : EnvSpec) (sym : Sym) (spec : CallSpec) : Prop :=
  CImplementsFrom L E Mem.EnvClosed sym spec

/-- **Source startup establishes `Inv`**: every startup memory of the
units (`InitMem`) whose static initialisers are defined (`StartupOK`)
satisfies it. -/
def StartupEstablishes (L : Linked) (Inv : Mem → Prop) : Prop :=
  ∀ m, InitMem L m → StartupOK L m → Inv m

end VerifiedCC.C
