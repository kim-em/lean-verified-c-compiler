# The AST-only image check and `CImplements.toImage` (milestone 14, split from #236)

Status: design note, for the coordinator's approval before any trusted
definition changes. Decision 79:b (Kim's, recorded on #290 and in this
PR's settled rulings): this part of milestone 14 goes ahead of the rest of the FFI
rollout. It was part of #236 (PLAN.md milestone 14, decisions 55 and
59–64), which keeps the rest of the milestone and cites this note for
what it owns. Requested by `verified_extern` for its full `lvcc` level
(#290, item 2c).

## 1. Goal

A user proves a C function correct about a frozen AST: `C.CImplements`
in the C semantics, for the post-intake units of that AST. After this
work the same proof holds of a linked, loaded image, without trusting
the frontend's elaboration (for claims about the AST) or the compiler:

1. **`CImplements.toImage`** (#240), in `Main`: from `CImplements` proofs
   for every entry the environment can call, the link premises and the
   safety premise (section 4, *Premises*: startup, call admission, and
   the environment assumptions of `docs/TRUST.md`), an `ImageGuarantee`
   for each call into the image, whose complete outcomes also need the
   environment-progress premise.
2. **The frozen-AST compile API** (#242): compile a given
   `LeanCFrontend.Ast.Program` through exactly
   `Driver.CUnit.compileProgram`, giving the object and a unit record
   that names the AST, not a source file.
3. **The AST-only image check**: `lean-cc --check-image` replays such a
   record from the AST (never by re-elaborating source) and establishes
   `LinkedFrom` for the units the proofs are about.

The C semantics stays trusted as the meaning of the AST, and a claim
about the C source text still needs the source-to-AST correspondence,
that is, the frontend (*Trusted base*, PLAN.md).

## 2. Scope

In scope: sections 4–7 and PRs 1–7 of section 9, the split's
completion criterion; PR 8 is a later migration, not an exit gate.

Not in scope, kept in #236 (milestone 14), which cites this note:
- the C-level first exit (#239's statements, #261, `c_exec`,
  `VerifiedCCLogic`), whose statement shapes section 3 fixes as this
  design's interface;
- memory-aware contracts (#237), contract libraries (#238);
- the frozen-versus-source parity exit (byte identity with
  pinned-environment `lean-cc -c`), which needs the frontend's
  `elaboratePinned` and #215;
- Lean-toolchain interop: Lake's C compiler (#243), `lld` and the checked
  Lake link profile (#244), visibility (#245), shared objects (#246),
  unwind information (#247), callbacks through environment function
  pointers (#248), Lean's emitted C (#249);
- the concurrent per-call corollary (requested by `verified_extern` and
  `lean-ffi-proofs`), outside milestone 14.

PIE executables are already on `main` (milestone 6's first slice), and
so is the foreign `PT_TLS` reader (#290's item 2, #296). This design
does not need either, and its fixture (section 7) links with an existing
profile through `lean-cc`. A `verified_extern` executable linked by Lake
also needs #290's item 2b (`lld`'s layout and lazy binding) and #236's
checked Lake link profile; shared-library coverage needs the PIC slice
(`docs/design/CODE-MODELS.md`, #266).

## 3. Interface consumed: the C-level statements

`toImage` takes these from #239 (TRUSTED, `VerifiedCCSpec`; their full
design is #236's first exit). This note fixes the shapes `toImage`
relies on; #236 cites this section for them.

- **`C.CallInTotal`**: total correctness of one call into the units from
  the environment, from `State.wait`: no undefined behaviour, no stuck
  state, no divergence, and either a matching `retOut` or a process end
  (`exit`, `abort`, or a modelled trap, `Beh.trap`) that the
  specification permits, with contract violations (`envBad`) excused.
  - Its **safety part** holds with no progress premise: no finite prefix
    of the call reaches undefined behaviour, including a prefix that
    ends inside a callback that never returns or after the environment
    idles (`envIdle`). In the general C-level statement this includes
    `asmIdle` during an inline-assembly block; units `toImage` takes
    have none (section 4). `toImage` uses it to discharge `compile_safe`'s
    premise for every source execution.
  - Its **totality part** has the environment-progress premise: between
    control passing to the environment and its next transfer of control
    or terminal state (an event that returns control or ends the
    process, or a silent trap, `.trapped` by `Step.asmTrap`), the
    environment takes finitely many
    steps; and each pending operation (an external call or an
    inline-assembly block) makes finitely many callbacks and takes
    finitely many environment turns in all, so it reaches its return to
    the units or a process end provided every callback returns. Time in
    callbacks into the units is not the environment's.
- **`C.CImplements units E sym spec`**: for an environment `E` and a
  relation on arguments, result and shared memory before and after (a
  `CallSpec`: its entry, `CallEntry`, is the trace before the call, the
  ABI arguments, the `callIn`'s operations, the shared view,
  `Mem.sharedView`, of the waiting memory before them, and the view at
  the last handoff before the call, `CallEntry.last`; `post` also gets
  the result, the shared view after the matching `retOut` and the
  invocation's trace); it
  covers the call from the waiting state, parameter binding included,
  and the admission condition: for every covered eligible target and
  each successful decoding in every outcome of the event's operations
  over `E.imageArea` (a call whose arguments do not decode is not
  constrained), a successful `BindRes` of the result slot, if
  any, and then `BindParams` of the whole parameter list, not a placement for each parameter separately (see
  `C.Step.callInUB`: a failure to bind after decoding is undefined
  behaviour). Which responses are the environment's violations, which
  are no source step, and in what order the operations are checked is
  the model's precedence, not this note's: see `C.EnvViolation`
  (`CallInShape` and `RetShape` for `callIn` and `extRet`,
  `AsmViolation` for assembly responses), `Mem.EnvBadOps` and
  `C.Step.callInUB`.
- **`C.CImplementsFrom`** with **`StartupEstablishes`**: the
  invariant-relative form over a private-state invariant `Inv`.

Each is about the actual waiting configuration of a call attempt: the
source `State.wait stk m` with its pending frames, and the trace before
it, which `C.openLTS` pairs with the state. So the contract in force is
the one for that history: for example, an `atexit` registered earlier,
or a nested callback's pending operation. A proof stated from an
abstracted context applies only through a proved abstraction (#236).
The forms take #236's source configuration `cfg`. `toImage` and the
handoff have an explicit hypothesis that the proof's `cfg` is the
default (default visibility, no attribute overrides), until visibility
(#245) makes it an input. The slice's refusal of symbol attributes (see
`Frontend.Slice.checkAttrs`) establishes the units' side of that
restriction, not the proof's `cfg`.

## 4. `ImageGuarantee` and `toImage` (#239's `ImageGuarantee`, #240)

`ImageGuarantee` is what `CImplements` means for the loaded image. It
covers every call to `sym` reached from a matching startup
(`ImageStart`) through a prefix with no contract violation by the
environment, whose entry pair has the entry-coverage witness below: a
reachable, admitted source call whose entry event the boundary relation
(`Abi.EvMatch`, decision 50, which relates events, not states) relates
to the target's, and the continuation invariant relating the two entry
states. The same source call derivation serves the admission check
before binding and the continuation after it. For such a
call, with no progress premise, every finite prefix of the image's trace
up to the first matched contract violation by the environment
(`envBad`), if there is one, is matched by a source prefix that has no
undefined behaviour (in `SafeAt`'s form, but given by the call-local
theorem from this invocation's witness, below). After that violation the
source stops (`.envWrong`), and nothing is promised. Under the environment-progress premise, the image
also does one of four things:
- returns as specified;
- ends the process as the specification permits;

and in these two complete outcomes the invocation's trace is matched
by the boundary relation with a source invocation's trace that meets
the specification's trace predicates. The predicates cover the
allocator observations #236's first exit requires on normal returns,
and the trace-dependent process ends. A `reuses` claim therefore
transfers for the actions the trace is complete for. The unobserved
actions need #236's separate ruling-out evidence (#236, *the trace on
successful return*). The invocation's trace starts after the entry
`callIn`'s operations. With no top-level turn, those operations can
include environment activity before the call, so they are kept for
admission but not counted as the invocation's. The trace ends at the
`retOut` of that dynamic frame, or at the process end. Nested
callbacks, including those into the same symbol, are inside it;
- or, with only a prefix guarantee (the target trace up to the event is
  matched by a source prefix that has no undefined behaviour, in
  `SafeAt`'s form, from the call-local theorem):
- ends in a witnessed stack-exhaustion fault (*Finite stack*). A
  stack-bound certificate discharges it only together with an entry
  headroom premise: a foreign caller may enter at any ABI-aligned stack
  pointer whose return slot fits (`docs/TARGET-SEMANTICS.md`), so the
  premise bounds the headroom at entry and accounts for foreign stack
  use before any nested callback;
- meets a contract violation by the environment during the call
  (`envBad`), which ends the guarantee, not necessarily the execution:
  nothing is promised about the trace after it.

The memory at `retOut` is part of the matched events, from lifting
restriction 10 (#36) with the boundary relation's memory snapshots
(decision 61:a), so there is no separate statement conjunct. The
specification's predicates are about the source invocation. The image
has a relation to that invocation through the boundary relation: bytes
at the snapshots, with one source witness for the entry, the result
and the return memory. A predicate on source-only facts that the bytes
do not determine (block identity, provenance, definedness) is
therefore about that witness, not something the image's bytes show. The
snapshot does not cover what the environment does after the last
top-level return; top-level environment steps (FOLLOWUP-7) are #36's
full lift, of which `toImage` needs only the snapshot part.

**Premises.** The link premises `SafeStatement` takes:
- `LinkedFrom`, which the image check establishes (section 6). Since
  #1076 it names the link with commons, `Link.linkWith commons`, with
  the common bases `commons` and the foreign components `foreign`, and
  the statements read the source those components resolve, `srcAt T
  units foreign` (VerifiedCCSpec/Correctness.lean; docs/design/COMMONS.md,
  section 3; with no common of ours it is `srcOf`). Two handoffs are
  delivered. The opaque path: `Main.Handoff.linkedFrom_of_check` takes a
  passing `checkFile` to a `Link.linkWith []` witness `L'` at the default
  `.exe` profile, for a checked shared object too (so it does not
  discharge a premise at the `.lib` profile; `docs/TRUST.md`, *Shared
  objects*), with no common bases (`ImageOpaque.checkFile_nil_linkWith`, PR 2, #1068). The
  commons path (#1167): `Main.Handoff.linkedFrom_of_checkCommons` takes
  units that `compileObj` compiles to objects, named by at least one name
  each, and a passing `checkFileCommons` of the checker's units of those
  objects, to everything `checkFileCommons_nil` gives of the one model `M`
  the check accepted, and makes `M`'s link `L`, the trusted `Link.linkWith`
  of its common bases and `ours ++ foreign` at the default `.exe`
  profile, a `LinkedFrom` witness with those common bases and foreign
  components (by `ImageCommonsFacts`' two facts of the model: its foreign
  components are foreign, and no placed section of our units misses its
  alignment). At a load bias (#1179),
  `Main.Handoff.linkedFrom_of_checkCommons_at` gives, for a PIE that
  passes `checkFileCommons` (which refuses a shared object), at every
  bias `Elf.File.BiasOk` admits, the image facts of the moved model
  (`PieTransfer.AtBiasImage`, which the opaque path's `AtBias` extends
  with its link), the moved model as the `Link.linkWith` of the moved
  common bases and components, and its `LinkedFrom` witness; unlike the opaque path, every winning common alignment divides
  the bias (`ImageFacts.commonAlign`);
- footprint coverage, exactly as `SafeStatement` states it:
  `∀ x, Open.footprint L st F x → E.imageArea x`, with `F` the
  interface `Open.ifaceOf (srcAt T units foreign) tags` (see
  `Open.footprint`, which includes the 16 bytes below `stackLo`). A file check
  cannot establish it for an arbitrary `E`, so it stays an explicit
  premise of the `E` the input proofs are about. Either the proofs are
  instantiated with an `E` whose `imageArea` is built from the loaded
  layout, or they come with coverage for their fixed `E`, or with a
  lemma that transports them to such an `E`. So reusing one proof across
  builds with different layouts or PIE biases needs one of these for
  each build;
- the source link's well-formedness (`(srcAt T units foreign).WF`).
  The driver's entry points check the raw source (`srcOf`) at link time
  by a decision procedure proved sound (`Driver.CLinkCheck.wfCheck`,
  `wfCheck_sound`; `docs/TRUST.md`), and `linkedFrom_of_check` does not
  return a source `WF`. The driver checks the `C.Linked` of the raw
  units with `C.Profile.base` for every unit (`CLinkCheck.problem_eq_none`),
  while `srcOf` gives each unit its recorded profile. For units the
  compiler accepts today the premise follows by two transports: the
  first, from the checked link to `srcOf T units`, holds because
  `C.Linked.WF` reads no unit's profile (only the step relation does,
  for a contract's standard); the second, units with no common
  definition, which is every unit the intake admits today, give
  `srcAt T units foreign = srcOf T units` (`Main.srcAt_eq_srcOf`).
  So the raw verdict is the resolved one. A resolved-source verdict for
  the commons path is pending with the bridge above;
- `Open.LinkLoaded`, the loader assumption, which stays trusted.

The guarantee is about the target semantics `Open.lts` as decision 50's
switchover delivers it (`docs/design/ABI-MATCH.md`, section 3), so it
carries that model's assumptions of the environment (`docs/TRUST.md`,
*What the open target semantics assumes of the environment*), and they
stay trusted. Which transfers between compiled and foreign code that
model represents, as which event (`callIn`, `extRet`, `callOut`,
`retOut`), and how the source classifies each event (an `envBad`, or no
source step) are that model's and the C semantics' definitions, not
this note's (see those rules, and `C.EnvViolation` and `Mem.EnvBadOps`
for the source). Events that compiled code produces on a covered prefix
are related by the proof, not assumed. A transfer the model does not
represent is outside the guarantee. Examples are a foreign sibling
call (`jmp leaf`) that keeps a compiled caller's return address, which
GCC emits at `-O2`, and a `longjmp` past a compiled activation.

Its safety premise is the one `compile_safe` needs: every source
execution from every matching start is free of undefined behaviour. It
has two parts:
- **startup**: `C.StartupOK S (pin units S L m)`, with `S` the source
  `srcAt T units foreign`, for every `m` with `C.InitMem S m` and
  `ImageMem units S L s₀ m` (the pinned memory: each block whose label
  has an address in the link sits at that address), before a startup
  state is chosen (see `ImageStart`, whose other branch is
  `.wrong`), proved on its own (for example by evaluation on the units'
  initialisers);
- **calls**: derived from the `CImplements` proofs when `E` admits a
  call only to a symbol with a proof, only with arguments and a shared
  entry state that satisfy its precondition, and with the
  admission condition. The premise quantifies over every call attempt
  `E` permits from every reachable source waiting state, top-level and
  nested, and every successful decoding, before the result slot and the
  parameters are bound:
  `C.Step.callInUB` goes from `State.wait` to `.wrong` when decoding
  succeeds but binding fails, so admission must hold of the attempt,
  not only of entries the target witnesses (`SafeAt` quantifies over
  all matching source executions).
  `E` admits a call by the waiting stack, as `C.ContractOK` selects the
  contract: through `EnvSpec.topLevel` only when the stack is empty, and
  as a callback otherwise: through a pending external call's
  `Contract.allowed`, or through a pending inline-assembly block for which `asmMemory` holds, the only
  kind that `asmRespOK` lets call back. The premise
  is that every contract that permits a callback into a proved symbol
  requires that proof's precondition, and that none permits a callback
  into an unproved one. For any block `toImage` admits, it also
  carries the main theorems' premise that the assembled code behaves as
  the block's contract says (`docs/C-SEMANTICS.md`, *Inline assembly*:
  a trap the contract rules out is no source behaviour, so it is not
  excused by an `envBad`). Today the slice refuses every `asm` statement
  (`slice.asm`), so the scalar theorem has no block and needs no such
  premise. Until both milestone 9's inline-assembly
  lowering has its boundary cases and #237 extends `AsmContract.allowed`
  with the shared state, `toImage` rejects bound units with a block for
  which `asmMemory` holds (a hypothesis that the units have none).
  Today `allowed` sees the trace, the operands and the proposed event,
  but not the current shared memory, which the block's earlier `asmStep`s
  can have changed (a callback's own operations are I/O only, by
  `asmRespOK`). So it cannot enforce a precondition on those bytes. The scalar
  exit does not wait for either.

Machine-stack headroom is a separate condition (above).

*Dated note, 22 Dec 2026 (#240, coordinator ruling on its design):*
the call-local refinement theorem below and PR 3 are dropped. This
changes the proof route, not the guarantee. `ImageGuarantee`
(`VerifiedCCSpec/ImageGuarantee.lean`) is derived from the whole-image
safe-program corollary (`compile_safe`), as the tracker theorems'
machine corollaries are (`TrackerTheorems/Top/Full.lean`: `image_outcome`
proves the source-side facts, and `machine_run` composes them with
`compile_safe`). The reason: `compile_safe` relates each machine
behaviour to a source behaviour from one matching start, and that
source execution passes through a waiting configuration just before
the call in related to the machine's (or shows the environment's
violation no later than it). `C.CImplements` is stated of every
configuration, not only reachable ones, so it applies at that
witness's own entry, whatever its private state, once the entry's
admission premises are shown there (`C.CallerStack`, `C.MInv`, the
invariant in every outcome of the operations, `C.SymAddr`, the
contract's permission, the precondition and `C.CallAdmits`), and gives
the entry, result and return memory of one source witness, as this
section asks. Entry coverage follows from the same case split. The
whole call-local proof route in this section (the continuation
invariant relating the two entry states and their shared bytes, and the
premise lists above and below) is superseded: case (B) relates the
machine's call in to the source's by the boundary relation's entry case
(address, operations, arguments, layout witnesses; `Abi.AbiMatch`'s
`callIn`), and a return by its `retOut` case (the result, and the
snapshot's bytes), not entry memories byte by byte. The current
premises are the definitions in `VerifiedCCSpec/ImageGuarantee.lean`
(in the plain form an admitted callback may enter a function with no
specification; the placement-fallback premise and
the invariant-relative form's premises, `EnvKeeps` and
`EntriesSpecified`, under which every entry is specified, are
explicit), and docs/TRUST.md lists the consumer's obligations.

**The call-local refinement theorem** is a new obligation (#240).
`compile_safe` and `compile_refines` match whole-image behaviours from
startup, not continuations from a particular call-entry pair, and two
executions can share an ABI prefix and entry snapshot while differing in
private state. The theorem says that from every entry pair that the
boundary relation relates and that a continuation invariant relates, the
image's continuation refines the source's continuation from that entry.
The boundary relation covers the ABI prefix only: its `callIn` case
compares the address, the arguments and the operation list
(`VerifiedCCSpec/Target/X64/Abi.lean`), and #36's snapshot part adds the
`retOut` snapshot, not an entry one. So the continuation invariant
relates private state (statics) and pending frames and, explicitly, the
shared bytes at entry after the call's operations and decoding: the
target starts with the shared memory the source proof reads. It is
established at every covered entry from `ImageStart`, by the
whole-image simulation up to that entry, not assumed from the boundary
relation alone; the entry-memory correspondence is part of this
obligation (PR 3).

**Entry coverage.** `ImageGuarantee` is about target calls that have a
related source entry, and admission is tested on the source side (#236's
scalar gate reads the decoded source memory, private blocks included),
so the handoff quantifies over every reachable modelled target `callIn`
event from `ImageStart`, before any admission test, and proves that each
has either a related source entry, reachable, admitted by `E` and
related by the boundary relation, with its continuation-invariant
witness, or a matched contract violation by the environment no later
than that event. A target call with no source witness thus cannot fall
outside both admission and the guarantee. `SafeAt` supplies whole-behaviour witnesses, not this result, so
it is part of the call-local theorem's obligation (#240), proved from the
whole-image simulation; without it the guarantee would say nothing about
an admitted call with no matching source entry. The witness is for that
dynamic invocation: a reachable source state at that frame, with its
private state and pending frames, not only an event that `Abi.EvMatch`
matches. The call-local refinement starts from that witness and
classifies the outcome up to that invocation's own endpoint. The
theorem also carries the environment-progress premise to the source
side.

**The invariant-relative form**, for proofs by `CImplementsFrom`: from
`StartupEstablishes` and every admitted entry's preservation of the
common `Inv` (top-level and nested entries alike). It also needs #236's
yield condition on `CImplementsFrom`: each proof establishes `Inv` at
every external call and every assembly block it makes that may read
and write memory other than its operands' (`asmMemory`: a `"memory"`
clobber, or a basic `asm` with a non-empty template, whether or not the
code accesses memory; #236, *the first exit*). This holds whether or not a callback is
admissible at once. It alone does not make a callback that the
contract admits only later, while the same foreign operation is pending, start from `Inv`
(the environment's steps in between may break it, and an earlier
callback during the same pending operation may return in between); with the next
premise, which covers the environment's steps, and the earlier
callback's return guarantee (`KeepsInv`), such a callback also starts
from `Inv` in every outcome of its own operations, even while an outer invocation is suspended (an invocation may
break `Inv` during its own computation, but restores it at each yield).
And it needs either a
proof that `Inv` is determined by a private-state projection that
environment transitions leave unchanged (an unescaped address alone is
not enough: a permitted `EnvOp.alloc` can rule out a placement of an
unrevealed static without touching its block) or a proof that every
environment transition between entries preserves or re-establishes
`Inv`. Either way, the proof must establish `Inv` in every `EnvOps`
outcome of each entry's operations, before decoding and binding (a whole
`Step` preserving it is not enough: an allocation can take `next` from
1 to 2 and the binding from 2 to 3, so `next ≠ 2` holds at both ends but
not after the operations). With these, it supplies `CImplementsFrom`'s `Inv` premise (the handoff
must establish its `SymAddr` premise for the attempt separately: in
`fuMem` a read puts `p` at 64 in one outcome and at 320 in another, so
even `Inv := True` gives no `SymAddr` at 64), and so derives the
call-safety premise and the image guarantee,
except where a permitted environment response takes the placement
fallback (`Step.envPlaceUB`, which `CallInTotal.safe` excuses and
`Sem.Safe` does not): `SafeAt` needs a further premise, for #240, that
no reachable source response from a matching start takes it, at an
entry, between invocations, or during one (an `envStep` of an external
call the invocation made) (an invariant can hold throughout while a permitted read
cannot place an unrevealed block, `mFr_read_fails`).
A function whose safety depends on a private divisor set by an earlier
call keeps its proof at the image. With only #36's snapshot part, there
is no separate top-level environment turn: with no pending call,
`Open.lts` bundles intervening environment effects into the operations
of the next `callIn`, `exit` or `abort`
(`VerifiedCCSpec/Target/X64/Open.lean`). So the transitions this form
quantifies over are the pending-call steps before a callback and each
entry's bundled memory operations, with `Inv` required at the modelled
entry after them, for the target guarantee. On the source side,
deriving `SafeAt` needs preservation over every enabled source
environment step: if #236's C-level `envStep` lands before the full
lift, a top-level source `envStep` is such a step even though the
target bundles it, so the premise covers it then. Preservation alone
does not match the traces. The target's `callIn` carries the bundled
operations, while the source has an `envStep` followed by a `callIn`
with other operations and a longer trace, and the boundary relation's
`callIn` case compares operation lists. So, until the full lift
relates the two, both snapshot-only forms (`toImage` and the
invariant-relative form) have a hypothesis that `E` admits no separate
top-level source `envStep`. This hypothesis restricts the first
version; it is not the minimal condition. A weaker one would need a
matching bundled source path for each target call, with safety kept
over the other paths, since `SafeAt` asks for safety of every matching
source execution. The snapshot-only target guarantee does
not wait for the full FOLLOWUP-7 lift.

`toImage` is sequential (the compiler's sequential target).

Exit: `toImage`, both forms, with the standard axioms only and the
independent-kernel check.

## 5. The frozen-AST compile API (#242)

A library entry and a `lean-cc` mode compile a given `Ast.Program`
through exactly `Driver.CUnit.compileProgram`, and return the object,
its unit record and the AST's hash.

**The intake.** The source path runs the intake (`frontendSlice`) before
`compileProgram`, and the intake drops unused system-header definitions,
so the frozen path runs the same intake, and the theorem's units are the
post-intake units: a proof states its theorems about the post-intake
unit, `intake ast inputs`, which is exactly what `LinkedFrom` names. The
intake is not a function of the AST alone: `Slice.prune` takes a
classification of system definitions. The frozen artifact carries the
intake's inputs with the AST, and the unit record, the replay and the
proof identity all use that same encoding.

The theorem is about whatever unit the intake produces, and the image
check, `LinkedFrom` and the proof all name that same post-intake unit,
so the classification decides which program is proved and compiled, not
whether the guarantee is sound. That lets this part go ahead of the
frontend's per-definition origins (kim-em/lean-c-frontend#200):
- **Interim classification**, on the published freeze
  (kim-em/lean-c-frontend#225: `Embed.Included`, its program and its
  `Pinned.Record`): a definition is a system definition when its
  location's file is a system file by the record's recorded inclusion
  searches: in short, every inclusion of it (an include-guard-skipped
  hit included) is either through a system root's search entry or a
  beside hit with at least one possible includer, all of which are
  system files; the file
  is reached from a system search entry's hit by a chain of beside hits,
  possibly of length zero; and no included file of its identity is a
  user file (where the candidate's or the primary file's identity is
  missing, a read digest equal to the primary file's vetoes it). The
  full rules are docs/LVCC-COMPILE.md's, *Frozen units*, *The
  classification*. The pinned frontend takes a file's role
  from the search entry it was found through, but its canonical identity
  from the first root containing its real path, so a header found
  through a system root nested in a user package root can have a
  user-root identity; the role, not the identity's root, decides. A file
  the record shows reached through both a system and a user lookup has
  conflicting roles, and its definitions are kept, as user ones. The
  primary file (`Pinned.Record.main`) enters as a user file with no
  search lookup, so it is seeded as a user occurrence and that role
  propagates through the identity mapping (a primary file also
  included through a system entry has conflicting roles). A pinned run
  records the primary file's canonical identity too (it asks for it,
  `realKey`), so a primary file that is a symbolic link to a file also
  found through a system root shares that file's identity, which is
  vetoed and its definitions kept; equal bytes stand in only for a
  record that lacks either identity. Kept too is a
  file whose role the record cannot recover: a quoted include found
  beside its includer inherits the includer's role, which the recorded
  query (directory and found path) does not keep, so a file reached
  that way is classified system only if every includer of it is, by the
  record, and otherwise its definitions are kept. The record keeps
  only the manifest's digest, not the roots' `system` flags, so the
  intake inputs carry the manifest itself (its canonical form, whose
  SHA-256 must equal the record's `manifest`), which replay validates
  as provenance (it is not part of the proof identity, section 6). A
  location's path is the lookup path, which can differ from the file's
  canonical identity (a system include `<./h.h>` gives `sys/./h.h`
  where the identity is `sys/h.h`), so the classification decides
  which recorded lookup paths are system, using the record's
  lookup-to-identity observations for its vetoes (a lookup path of an
  inclusion is system only if every other path of its identity that an
  inclusion directive found, or that is the primary file, is, a resource
  or existence query's path, `__has_include("../sys/h.h")` say, being no
  evidence, and its identity
  is not the primary file's, nor, where the record lacks either
  identity, its bytes the primary file's), and a location is system only if its path is one of
  those lookup paths, spelled exactly: a `#line` location named
  `sys/h.h` is user when only `<./h.h>` was found, though `sys/./h.h`
  resolves to `sys/h.h`. The classification is then a function of the
  frozen literal and that manifest, so it replays exactly. Its
  limitation is `#line`: a user file can give a definition a presumed
  name spelled exactly as a recorded system lookup path (`#line 10
  "sys/h.h"` where a system lookup found `sys/h.h`), and it is then
  classified as system: pruned if
  eligible for `Slice.prune` and unreachable from a kept definition,
  that is, removed from the proved unit and from the emitted object (an
  unused `static` helper, say, which the reference scan finds no use of
  in its unit, and which, of internal linkage, no other unit could have
  resolved, C17 6.2.2p2-3; a representative entry with external
  linkage, or one with a retained symbol attribute, stays, though a
  name it shares with a pruned representative goes with that entry:
  docs/LVCC-COMPILE.md, *The classification*, on shared names). That is the classification's
  only effect: it selects `Slice.prune`'s removals (see
  `Frontend.Slice.prune` for its candidates), and grants no other
  system-header leniency: frontend leniency is applied before the
  freeze, and replay does not rerun elaboration. This changes which program is
  proved, not the guarantee about it, and the consumer proves about the
  post-intake unit it can inspect. The documented limitation is removed
  by the origins below. This is a scoped exception, owned here, to
  #236's first-exit rule that occurrence-bearing intake never drops a
  definition by `loc.file` alone: it applies only to frozen units on the
  published freeze, before the origins, and #236 cites it. The source
  path and the frozen path need not share a post-intake unit meanwhile;
  that is the parity exit's concern (#236).
- **With per-definition origins** (lcf#200, at the later repin to the
  frontend commit that completes milestone 16): pruning is keyed by the
  origins the frozen AST carries, and a definition is pruned only when
  all its origins are system occurrences, as #236 owns for the source
  path. The interim rule is then removed.

**Checks.** `frontendSlice`'s checks are listed. Those that the AST and
the intake inputs suffice for are run by every AST-only entry and by
replay, each at the stage the source path runs it (before or after
pruning). The others need source text, tokens or the preprocessor (GNU
case ranges are refused from the preprocessed text, a policy refusal of
the slice). Those that remain protect the
correspondence between source and AST, which for a frozen unit is
outside the theorem. Some of them also enforce the documented
GCC-compatible profile of the source path, which the theorem about the
AST also does not need: for example the volatile-designator refusal and
the elaboration-time profile refusal, before folding, of `__atomic_is_lock_free` (see
`docs/C-SEMANTICS.md`). So a frozen acceptance is no evidence that
those guards passed; until the frontend's pinned elaboration records the
source facts they need (lcf#200's `elaboratePinned`), the frozen path
does not run them, so it can accept a unit the source path refuses.
That gap affects only the parity exit (#236), not this guarantee.

**Well-typedness.** Every public entry point that takes a frozen AST
checks it with the frontend's `WellTyped` checker first, as the driver
does after elaboration, and checks the pruned unit again, since
`compileProgram` alone accepts ASTs that describe no valid C program.
The replay of a frozen record, the image check's included, makes the
same checks in another order, the record's stored unit's first
(`Driver.AstRecord.checkParsed`, then `checkFrozen`), so when both
units are invalid the stored unit's diagnostic is the one reported; a
recomputed unit that differs from the stored one is checked itself
(`FrozenIntake.checkPruned`) before the mismatch is refused.

**Accepted configurations.** `compileProgram path tag prof cm hidden lvl lines maps p`
takes the tag, the semantic profile, the code model `cm`, the third
field of `Compile.Opts`, which the driver derives from the recorded PIE
and PIC levels together (`CUnit.codeModelOf pie pic`: `pie` at a PIE
level above 0, else `pic` at a PIC level above 0, else `nonPic`; so
`pie = 0, pic = 2` is `.pic`, with its local aliases), and (since #424,
after the reviewed baseline) the optimisation level `lvl`, its fifth
field `optLevel` (the fourth, `hiddenDefault`, is `hidden`, `false` for a
frozen compile and its replay; the sixth, `debugLines`, is `lines`, set
from the debug level since D1b3a, `false` for a frozen compile and its
replay; the seventh, `debugPrefixMap`, is `maps`, the
`-fdebug-prefix-map=` maps at a debug level above 0 since D1b3b, `[]`
for a frozen compile and its replay) (see `Driver.CUnit.compileProgram`, `Compile.Opts`), `-fvisibility=` has no
effect on `srcOf` yet, and the driver accepts the split-section flags
only as layout no-ops (`docs/DRIVER.md`, *Code-generation settings*,
#466). So the frozen API and its replay accept, of these settings,
what the driver accepts, with the same meaning (default visibility,
which the source driver checks as the effective value, the last
`-fvisibility=`, and the frozen command line as its one accepted
spelling, `-fvisibility=default`, refusing any other even when a later
one restores the default; the section flags, the
optimisation levels and the PIE levels as the driver takes them, the
section flags as provenance). They refuse other visibilities until
visibility (#245) gives them a meaning, and treat the section flags as
provenance until the per-symbol split (#244) gives them one. Apart from
these, `--compile-frozen` takes only the flags docs/DRIVER.md, *Frozen
units*, lists, and so refuses some the source driver accepts
(`-fomit-frame-pointer`, and `-fpic` and `-fPIC`: a frozen unit is
compiled at PIC level 0), which neither issue changes.

**The unit record.** One format serves both producers. This note
describes the reviewed baseline, version 1. PRs 5–6 use the shared
schema version and every `Compile.Opts` field at their implementation
revision (#473's version 2 adds the profile's edition; #469's version 3 makes
the visibility a theorem input; #424's version 4
makes the optimisation level an option and part of the identity,
`docs/design/OPT.md`, section 6 below). The format is the
`vcc-ast-record` sidecar (version 1) that #290's interim `lean-cc -c
-fvcc-ast-record=` CLI emits (`producer.input` `"c-source"`,
`docs/LVCC-COMPILE.md`, `Driver/AstRecord.lean`), and this API
(`producer.input` `"frozen-ast"`). Version 1 already embeds both the
pre-intake AST (`ast.document`, with its hash) and the post-intake
unit's canonical encoding (`unit.document`); a frozen record does too,
and a frozen check refuses a record whose pre-intake AST is missing,
never falling back to source elaboration or a frontend resolver, since
pruned helpers cannot be recovered from the post-intake unit. It records
the intake inputs (`intakeInputs`, kind `"system-files"` for the CLI;
kind `"pinned-record"` here, with the manifest, the system-root names,
and the record's full lookup evidence (the whole `Pinned.Record`, or
an equivalent: the lookup-path-to-identity observations and, per query,
how the file was found, beside its includer or through which search
entry, `FileQuery.find`, so user, system and ambiguous hits are all
reproduced and replay prunes the same helpers without the original
checkout, symbolic links included)
and the canonical identities of files read under system roots; kind
`"origins"` once lcf#200's origins land), the effective configuration
and the unit tag. A frozen record carries the manifest digest and the
logical primary file in place of the CLI's source block. A frozen
object carries a unit note (`.note.vcc.unit`, as a `-c` object does)
as well as its sidecar. The image therefore shows every frozen unit
that it contains, and a sidecar is found from its note, not from the
object's file name. An object whose note is absent is section 6's
foreign case. `compileProgram` takes a tag that determines internal
symbols and placement anchors, which `-c` derives from the resolved
physical path; the frozen path derives it from the logical root and
path instead, so a frozen artifact replays in another checkout. A
logical root name is not link-wide unique, nor is a package name, so
the tag also includes a replayable namespace unique among the linked
inputs (the package name with its manifest's digest; the record's
`config.unitTag` is structured as namespace, root and path, with the
CLI's namespace and root null); duplicates are a link error naming
both. The namespace is only as distinct as its inputs: two packages
with the same name, the same canonical manifest and the same relative
source path get the same tag even with different C units, and such a
link is refused. The full tag must be unique across the linked units,
so two files of one package are distinct by their paths, and distinct
package names or manifest digests are needed only for units with the
same logical root and path. A frozen replay keeps the producer's
executable digest as provenance, not as an equality with the checker:
an independently built checker of the same sources and pins is
allowed, under section 6's trusted premise on the effective
definitions.

Exit: the API on a scalar fixture and on an aliased system include
(`<./h.h>`) whose unused helper is pruned, a link test of two separately
compiled units with the same package name, root name and relative
path in packages that differ only in their manifest digests (accepted), the same with identical
package names and manifests (refused, naming both), and a test that the classification of a replayed unit equals the
original's. A unit including the pinned `lean.h` is not an exit
criterion here: on the pinned toolchain `lean.h` includes `<math.h>`,
which the bundled sysroot lacks, so it needs #236's pinned header tree
and the frontend's overlay; it joins the exit once those are available.

## 6. The AST-only image check

`lean-cc --check-image` (`Driver/CheckImage.lean`) accepts unit records
of the frozen path alongside today's source records. For each frozen
record it replays compilation from the recorded AST and intake inputs,
never by re-elaborating source: it recomputes the post-intake unit as
`intake ast inputs`, checks it is the unit the record embeds, and
compiles it with `compileProgram` under the recorded configuration.
Each visible note is bound to its replay: the selected sidecar's
replay must give exactly the note (its whole descriptor: tag, assembly
hash, PIE level, optimisation level, stack-clash setting, namespace, root and path): the
replay against its own object is `Driver.AstRecord.checkFrozen`'s note
comparison, and the binding in an image is `CheckImage.sidecarOf`'s
replay looked up by the image note's whole descriptor (a source unit's
replay, `CUnit.compileRecorded`, compares the assembly hash instead).
So a stale sidecar is refused when the note's tag or hash shows it,
and a rebuilt unit's new code is not then modelled as foreign. A
rebuild that changes the AST but not the assembly (an unused
declaration added) is not detected this way. That is sound, because
`LinkedFrom` holds for the replayed program, and the identity
comparison catches it when the consumer's certificate is the new
program's. In
the frozen-certificate mode, the check takes inventory of every unit
note in the image, including those of ordinary `lean-cc -c` objects
with no AST record. Every visible frozen note needs an AST record whose
replay gives it, and the certificate covers the units the link kept (a
unit discarded whole is listed, not compared). It refuses any other
note, without taking today's source-replay path for it
(`CUnit.compileRecorded`); the existing mode keeps that path.
This is the replay `lean-cc --check-ast-record` already does for one
`"c-source"` record and its object (`Driver.AstRecord.checkWith`,
#298), extended to the frozen record's intake inputs and to every
record of a link.

**The C target.** The handoff fixes the C-level target to
`Target.x86_64_linux`, as `SafeStatement` instantiates `srcOf`. The
reader accepts only a C proof at that target, compared in full and not
by name, since `C.Linked.WF` compares target names only, and a target
with the same name but another plain-`char` signedness would give a
different source semantics.

**Proof identity.** The theorem is about the post-intake units, so the
identity is the theorem's complete ordered unit list, `List (Opts ×
Ast.Program)` as `LinkedFrom` takes it (`VerifiedCCSpec/Correctness.lean`),
with each unit's effective `Compile.Opts`, not a set of independently
certified records. A unit's part of it is `Driver.AstRecord.identity`
(#298): see that definition for what it includes (the post-intake unit's
canonical encoding and its `Compile.Opts`) and what it leaves out as
provenance. The check checks it in two steps: the ordered programs
and profiles against the certificate the consumer supplies, and then
the full list, rebuilt with the records' tags, code models and
optimisation levels, as the
exact input of placement and `toImage`. The C proof is about the post-intake programs and the
source-model settings (what `verified_extern`'s reader extracts from
`LeanCImplements`), not the package-derived tags, so one C proof can
serve builds with different namespaces: the checker forms the tagged
list from the proof's programs and the records' `Compile.Opts` and
checks that each record's semantic profile is the proof's source-model
setting. So the certificate supplies the ordered programs and their
profiles, from the C proof. The records supply each unit's tag,
code model and optimisation level (an `-O1` unit is not an `-O0` one:
they select different code for a scaled index), which the checker adopts after checking that they are the
accepted configuration (section 5). The checker returns the whole list,
and `toImage` is instantiated with exactly that list. Provenance is not
a direct field of the identity, but the namespace and the PIE level
enter it through the tag and the code model, so two builds that share a
C proof can have different lists. Tags taken from the records cannot be checked against an
independent list, so the check claims only what placement detects: a
unit with code or data has its section anchors located by the tag
replay supplies, so a tag change that invalidates placement is caught,
but not every swap: two units with identical private data that differ
only in an unused declaration place the same bytes at both anchors,
which is sound for the reconstructed `LinkedFrom` (each unit's bytes are
where its tag says) though not rejected; a declaration-only unit has no
tag-dependent code or data placement in the image, though its note
takes part in the inventory and in the one-tag-per-unit check. The
checker supplies evidence for the link premise only; instantiating
`toImage` with the tagged list (with PR 4's lemma that `srcOf` does not
depend on the options the checker adopts from the records: stated as
invariance of `srcOf` under equality of the ordered ASTs and profiles,
which is all it reads, so it covers the tags, the code models and, since
#424, the optimisation levels at once) is the consumer's step, exercised in PR 7. This repository exports the identity encoding
(`Driver.AstRecord.identity`, `sameIdentity`) and, from PR 6, the
ordered-list comparison (`Driver.ImageCert.check`), the cross-repo interface with
`verified_extern` (its milestone 8). The check requires the replayed
ordered programs and profiles to equal the proof's exactly, by the
structural comparison of the trust boundary below (canonical text is
only a fast path, and a
digest is only a lookup key); that list is of the frozen units the
link kept (a discarded frozen unit's visible note needs its AST record
too, for the inventory, but is not in the certificate), and a record of
an input outside every frozen unit, such as an ordinary source record,
is refused in the first version
(modelling such an object as foreign code is later work), since an extra unit could turn an external call governed by `E` into an
internal one. The first version refuses only the records it sees: the
driver-managed link (`Driver/Main.lean`) checks that notes found in its
inputs survive, but cannot identify a `lean-cc` object whose note was
already absent, which `docs/TRUST.md` treats as foreign code. Such an
object is then modelled as foreign, opaque and intercepted at its
labels, with its conformance to the contracts the environment's calls
meet trusted as for any foreign code; so the guarantee holds with that
trust, and the stronger claim (every compiled input is a proved unit)
needs producer provenance reconciled against the selected inputs, later
work, which the consumer's gate may require. A mismatch is rejected even when the image bytes match.
The pre-intake AST and intake inputs are provenance, checked by replay
(`intake ast inputs` gives the recorded unit); two inputs that give the
same post-intake unit are the same theorem input, and accepting either
is sound.

Only then does it run the image check on the replayed objects. On the
opaque path (no common of ours) its placement result with the
successful replays gives `LinkedFrom` for exactly that list
(`Main.Handoff.linkedFrom_of_check`). As today's record replay does (`CUnit.hasCheckedBytes`), it
refuses a list, empty or declaration-only, with no unit that has
checked bytes. A unit whose only definitions are common symbols is a
third case: it is not declaration-only, and it is checked through the
link's evidence (docs/design/COMMON-EVIDENCE.md), so a success compares
compiled bytes or, for such units, their common contributions with the
link's. For a link with such units, the evidence check (Q7 PR 2) states
what an accepted verdict establishes about the image and the input
witness (`checkFileCommons_nil`), which supplies the replay
correspondence; the bridge from it to `LinkedFrom` with common bases is
follow-up work (section 4, *Premises*; COMMONS.md, section 8).

**Trust boundary.** The check is an executed program, not a kernel
proof: its soundness lemmas (`ImageCheck.checkFile_nil`, and the
replay's correspondence with `compileObj`) turn "the checker returned no
problems and replay produced these objects" into `LinkedFrom`, and the
run supplying those facts is trusted tooling, as for every image check
today (`docs/TRUST.md`: `compileUnit` does not reduce in the kernel, so
`cc_compiled` is checked by evaluation). No native-evaluation axiom
enters a theorem: `toImage` is conditional on `LinkedFrom`, and the
consumer's guarantee states that the run of the checker is trusted.
The facts the run supplies are bound to the exact file it read, to the
replayed objects, and to the bases and foreign components of the model
it built. The consumer's `LinkedFrom` is for a link determined by that
model, not for one the consumer chooses: on the opaque path the checker's
model `L` is a `Link.link` result, and the `LinkedFrom` witness is `L'`,
the `Link.linkWith []` link of the same components at the default
`.exe` profile (as `L` is, for a checked shared object too), with `L`'s
pieces, boundary, symbols, volatile table and image facts transported to it
(`ImageOpaque.checkFile_nil_linkWith`, `Main.Handoff.linkedFrom_of_check`). `docs/TRUST.md`'s loader assumption still applies
(*The loader assumption*: the image the check reads is the one the OS
loads). The certificate reader and the AST codec are trusted too. The
comparison is of the decoded programs, structurally, after the
canonical texts' digests (a lookup key) agree; the texts are canonical
encodings (`Ast.JsonCodec.encodeChecked`), so a consumer's handoff that
compares texts is about the compared program only if its
`Ast.Program` encodes to the certificate's text. Replay's check that
`encode (decode doc) = doc` gives canonicality only. Linking the
document to the proof's program also needs `decode (encode p) = p`,
and that was false for an earlier pin, which wrote an enum's compatible
integer kind by name, so that a `.bits` width was lost (`wEnumInfo`)
and two programs that differ there, which `C.Linked.WF` can tell apart,
shared one document; the current pin keeps the width
(lean-c-frontend#276), but the codec is still not trusted for it. It is checked instead, by a
structural comparison with `Ast.Program`'s derived `BEq` (the pinned
`Program` derives no `DecidableEq`). That comparison runs in the
executed, trusted checker unless a `LawfulBEq` proof is supplied, and
the same comparison serves production and the handoff. The consumer's handoff decodes the
replayed documents and compares them structurally with the programs
taken from its proof. The frozen API checks `decode (encode p) = p` on
its input before it publishes a record, and refuses a program the codec
cannot represent. The text comparison is then only a fast path. Even with that check,
the reader's extraction of the programs from the right theorem stays
trusted until it is proved separately.
The consumer's proof, `toImage` and the `lean-cc` that replays must use
the same definitions of `VerifiedCCSpec`: one `lean-verified-c-compiler`
revision for all three, as `docs/LVCC-COMPILE.md` (*What a consumer
trusts at `lvcc-compile`*) already requires. The comparison of ASTs,
target and profile cannot establish it, since one AST can mean
different things under two revisions of the semantics, and nor can the
record's executable digest. The same revision is not enough by itself:
the definitions must be the same effective ones, including the resolved
dependency revisions (Kraken and the others `lake-manifest.json` pins),
which a downstream workspace could override. The record's `pins`
(`Driver.Pins`) and its executable digest are what the build claims,
not evidence of what it used. So the consumer's gate takes a trusted
premise: the replaying `lean-cc` was built from that revision's sources
unmodified, with exactly its pinned dependency checkouts
(`scripts/check-pins.sh`), and the consumer's proof and its `toImage`
instance are checked against the same unmodified sources: the theorem's
`Compile.compileObj` is defined outside `VerifiedCCSpec`, so a local
change on either side breaks the correspondence. Then the replay's
`compileObj` is the one in the theorem the consumer instantiates, and
the consumer's resolved pins equal those pins. `check-pins.sh` checks
pin strings, not this equality, which stays trusted.
A modified or overridden build establishes placement only for its own
compiler, not the `LinkedFrom` that `toImage` takes.

**Theorem options and driver settings.** The identity compares
`Compile.Opts` (see that structure and `Driver.AstRecord.identity`),
which is what the theorem takes and what `compileProgram` uses. Since
#424 the optimisation level is a field of `Compile.Opts`, and so part
of the identity (AST record version 4; version 5, D1b3a, adds
`debugLines`, version 6, D1b3b, `debugPrefixMap`, and version 7, S2a-0
of #1037, the profile's trailing-array level, `flexArrays`;
`Driver.AstRecord.identity`); at
the reviewed baseline (version 1) it was provenance, as it did not
change what `compileProgram` did then. The other recorded driver
settings (the raw PIE and PIC levels beyond the code model they select:
`-fpic` and `-fPIC` give one code model, `pic`) are provenance: replay checks that they
are the accepted configuration (section 5) and match the record, not
part of the identity.

**Load bias.** `ImageCheck.checkFile_nil` gives the model at link
addresses. For an `ET_DYN` image (a PIE or a supported shared object)
loaded at a bias `β` that `Elf.File.BiasOk` admits, two theorems supply
the rebased premises. `PieTransfer.checkFile_nil_at` gives the checker
model's facts at the bias (`PieTransfer.AtBias` of `L`), which
`Open.LinkLoaded` and the footprint premise use. `Main.Handoff.linkedFrom_of_check`
gives the `LinkedFrom compileObj` witness at the bias: `L'.rebase β`,
the opaque `linkWith []` witness `L'` moved by `β`, at the placed bases
moved by `β`. Both are of the default profile `.exe`, for a shared object
too. For a fixed-address executable the link addresses are the run-time
ones.

Exit: the check accepts a frozen fixture's image and rejects, with a
message naming the unit: a changed post-intake unit with identical
bytes (an unused user declaration added), a replayed list with an extra
or missing unit or a different order, an extra linked object whose
source record is visible but absent from the certificate (refused), a
changed semantic profile, a tag change that invalidates placement, a
digest collision injected at the lookup boundary (both documents
otherwise valid, rejected by the theorem-input comparison), and a
duplicate tag.

## 7. The loaded-call fixture

One linked fixture from a frozen unit discharges `toImage`'s premises
together (startup, footprint coverage and the boundary relation) for an
admitted call in a loaded image and transfers a memory postcondition
through a matching return, following the loaded-call witnesses of
`docs/TRUST.md` (`cc_premises`, `cc_call_return`), with the image
checked by the AST-only check. Unlike `cc_premises`, which constructs
`LinkedFrom` separately, the fixture obtains its `LinkedFrom` from the
successful AST replay and the checker's placement result (section 6),
so it tests that handoff (`Main.Handoff.linkedFrom_of_check`, PR 7's
first part: a passing check of the objects `compileObj` gives is a
`LinkedFrom compileObj` link at the placed bases, and, for a PIE, at
every admissible bias at the bases moved by it): a conditional theorem whose exact replay and
placement facts come from the executed checker, as section 6's trust
boundary states, not a kernel proof of the concrete link premise. It
links through `lean-cc`'s checked link path, which `Driver/Main.lean`
selects for C input or a recognised unit note, an object's frozen unit
note (section 5) among them; PR 6's second part adds the replay of a
frozen note in a checked link (not a hosted one with effective lazy
binding or `-static`, which `-fvcc-require-image-check` refuses). The
chosen profile supplies its own flags; of the startup, the image check
requires in both profiles the entry to be `_start`, in executable code
outside the checked units, and the freestanding driver also checks its
startup's bytes and call of the checked `main` (`checkStartCall`), while
a hosted startup's behaviour stays the trusted premise of docs/TRUST.md, which
the fixture states. The driver hands the frozen note to AST replay from its record
(`-fvcc-frozen-record=`, docs/DRIVER.md, *Frozen units*); a plain
successful link is not the checked delivery path.

## 8. Dependencies

| Needs | For |
|---|---|
| #239's C-level statements (TRUSTED: `C.CallInTotal`, `CImplements`, designed in #236's first exit, which ships the scalar statements without memory-aware contracts) | PRs 2–4 and the fixture, where they are consumed; not PR 1 (the snapshot work) nor the compile and replay chain (PRs 5–6). `ImageGuarantee` is an output of this series (PR 2), not a prerequisite |
| #237 (memory-aware contracts) | only image work whose contracts read memory, such as section 7's memory postcondition if its contract reads environment memory; not the scalar statements or frozen compilation |
| #36, the restriction-10 lift with the boundary relation's snapshots (decision 61:a) | the memory facts after `retOut` |
| decision 50's full switchover (#230 merged; PR C1, #284, merged, is the C side and leaves `Correctness.lean` unchanged; the later part of PR C switches `Open.lts` and the main statements to `RefinesBy`, `docs/design/ABI-MATCH.md` section 10) | the theorem chain: until the main statements relate `Abi.EvMatch` events, `compile_refines` does not give the boundary relation `toImage` states |
| the lvcc CFrontend repin (landed, #294: published frontend `main`, `521a0a90`, with the `LeanCFrontend` rename) | sections 5–7: the frozen AST is a `LeanCFrontend.Ast.Program` from `include_c` |
| intake prerequisites for `lean.h` (string-literal arrays, #226, and the others #236 lists; `void *` and pointer conversions landed in #221) | a later `lean.h` fixture (with #236's pinned header tree and the frontend's overlay), not this design's exits; the scalar fixture needs none |

Not needed: lcf#200's outstanding deliverables (`elaboratePinned`, the
occurrence list with origins, the sidecar resolver), #215, the PIC shared-library slice (#266; PIE executables have landed),
the foreign `PT_TLS` reader, and the Lake integration. Each is needed by
#236's later exits or by a Lake-linked `verified_extern` image, not by
this part.

## 9. PR series for implementation

Each PR has its own Codex rounds. `Correctness.lean` statement text waits
for Kim's review.

1. **#36's snapshot part**: the memory at `retOut` in the matched
   events, through the IRs and the target, with its refinement proofs,
   first, so the trusted statement can state the memory-aware guarantee.
2. **TRUSTED: `ImageGuarantee`**, in `VerifiedCCSpec`, in either order
   with #239 (with #239's statements alongside it if those have not
   landed); statement only, after (or with) PR 1.
3. **The call-local refinement theorem** (#240, part 1), with its
   continuation invariant, the entry-memory correspondence included,
   established from `ImageStart`. *Dropped, 22 Dec 2026* (the dated note
   in section 4): `toImage` is derived from `compile_safe`.
4. **`CImplements.toImage`** (#240), both forms; standard axioms and the
   independent-kernel check. Since 22 Dec 2026 in stages: the trusted
   statements, which S1 delivers together with item 2's statement
   (`VerifiedCCSpec/ImageGuarantee.lean`, with non-vacuity tests,
   `tests/lean/ImageGuaranteeTests.lean`), then the proofs: the C-level safety and
   entry lemmas with the composition with `compile_safe`, then the
   invariant-relative form.
5. **The frozen-AST compile API** (#242): the library entry and
   `lean-cc` mode, emitting the same `vcc-ast-record` format as #290's
   interim CLI (a second producer, `"frozen-ast"`, which replaces the CLI
   producer for frozen inputs; no second format), the intake inputs with
   the interim classification,
   `WellTyped` checks, the unit record and tag, on the frontend pin
   that #294 landed.
6. **The AST-only image check**: frozen records in `--check-image`, the
   identity encoding exported for consumers, the inventory requirement,
   the driver's recognition of frozen records for the checked link path,
   and the rejection tests; checker evidence only, no theorem
   instantiation.
7. **The handoff and the loaded-call fixture** (section 7), split as
   section 10 describes: 7a, the checker-to-`LinkedFrom` handoff, needs
   only 6; 7b, the fixture where `toImage` is instantiated with the
   checker's evidence, needs PRs 1, 2 and 4 (PR 3 was dropped, section 4's
   dated note).
8. **Origins** (a later migration, not part of the split's
   completion), after the later repin to the frontend commit that
   completes milestone 16: the `origins` intake kind and origin-aware
   frozen compile and replay, replacing the interim classification
   (verified_extern's milestone 8 needs it).

PRs 1, 2 and 4 and PRs 5–6 are independent chains; 7a needs 5–6 and 7b needs both; 8 needs 5–6 and
the later repin.

## 10. Open for the implementing PRs (deferred to implementation)

This is the one list of what is left to the implementing PRs. Review
findings here do not touch a theorem or hypothesis this note states,
the soundness boundary or the trusted base, and are not paraphrased:
each line links the round and names its finding numbers.

**Design items.**
- PR 5 (answered by PR 5, docs/LVCC-COMPILE.md, *The record* and *Frozen units*): the intake inputs are kind `"pinned-record"`, the manifest's and the pinned record's canonical texts; the record has one version for both producers (version 1 when PR 5 was planned, as section 5 describes; version 2 since #473 added the profile's edition, `config.profile.std`, which PR 5 implements; version 3 since #469 made the visibility a theorem input; version 4 since #424, whose identity names the optimisation level; version 5 since M11 D1b3a, which records the debug settings and whose identity names `debugLines`; version 6 since M11 D1b3b, which records the debug prefix maps and the compilation directory and whose identity names `debugPrefixMap`; version 7 since S2a-0 of #1037, whose profile names the trailing-array level, which both producers now write); the shared fields are all but `producer.input`, `intakeInputs`, `config.unitTag`'s namespace, root and path, and `source`, which a frozen record replaces by `frozen`.
- Moved from PR 5 to PR 6 (answered by PR 6's second part, tests/driver/image-ast.sh, the driver's checked link): section 5's link test of two same-path frozen units (accepted with distinct manifest digests, refused with identical package names and manifests). A checked link of frozen objects needs the driver to replay frozen unit notes, which is PR 6's (a partial link, `-r`, replays none, and PR 5 already passes a frozen note through one); PR 5 tests the tags' distinctness and equality at the record level, and the replay paths (a checked link, and `--check-image` replaying the image's notes) refuse a frozen note by name without its AST record.
- PR 6 (answered by PR 6's first part, docs/LVCC-COMPILE.md, *Checking an image of frozen units*): the certificate format the consumer's reader supplies, `vcc-image-certificate` version 1 (version 2 since S2a-0 of #1037 added the profile's trailing-array level): the ordered programs in their canonical text and their profiles, with no C target (the program names its target; the handoff fixes the C one). The moved link test above is PR 6's second part, the driver's checked link of frozen objects (`-fvcc-frozen-record=`, docs/DRIVER.md, *Frozen units*).
- PR 4: the proof that `srcOf` depends only on the ordered ASTs and profiles (so not on the tags, code models, visibilities or optimisation levels the checker adopts from the records), or the checked instantiation that replaces it.
- PR 7: the fixture's environment and contract. PR 7 is split (ack 130): its first part is the checker-to-`LinkedFrom` handoff (`Main/Handoff.lean`); the fixture itself, which instantiates `toImage`, is its second part, after PRs 1, 2 and 4 (#36, #239, #240), and states its startup premise per profile: a freestanding profile's machine startup from `checkStartCall`'s evidence (the C startup condition, `C.StartupOK`, established separately), a hosted one's as docs/TRUST.md's trusted premise.

**Interim classification and intake (PR 5, PR 8).**
- [round 8](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7826235804) P3 15–19; [round 9](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7826417388) P3 8, 9; [round 10](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7826609368) P3 9; [round 12](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7826975708) P3 7; [round 13](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7827203670) P3 3–5; [round 16](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7827789007) P3 4, 5; [round 17](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7828010126) P3 5–7.

**Replay, inventory and rejection tests (PR 6).** Answered by PR 6's first part (tests/driver/image-ast.sh, tests/lean/ImageCertTests.lean; round 15 P3 4 and 5, round 8 P3 21 and round 20 P3 4 by PR 5's tests), but for round 8 P3 28 (the nonzero-bias handoff) and round 12 P3 10 (the `Object.vols` adapter), moved to PR 7 and answered by its first part (`Main/Handoff.lean`: `place_component` and `compileObj_vols`, the latter removed by volatile part (c)'s c-1c-i when placement started carrying the table, `linkedFrom_of_check` at every admissible bias, `linkedFrom_rebase`; tests/lean/HandoffTests.lean, `cc_linkedFrom_at` at the bias `0x200000`), and round 18 P3 3 (an overridden build), a trusted premise that docs/LVCC-COMPILE.md states (a ruling of 2026-12-18), with PR 7's first part's tests, which simulate another build by editing this build's record: an assembly-digest mismatch is refused at the replay, and a producer-digest-only substitution is accepted, the premise's case (tests/driver/image-ast.sh, ack 130); and for PR 6's first part's own deferred cases, the tag-placement and real PIE-sidecar tests, in [#651](https://github.com/kim-em/lean-verified-c-compiler/issues/651).
- [round 8](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7826235804) P2 27, P3 20, 21, 28; [round 9](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7826417388) P2 12, 17, P3 15; [round 10](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7826609368) P3 11, 12; [round 11](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7826789606) P2 5, P3 3; [round 12](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7826975708) P3 9, 10; [round 13](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7827203670) P3 6, 7; [round 15](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7827585530) P3 4–7; [round 16](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7827789007) P3 6, 7; [round 18](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7828248639) P3 3; [round 19](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7828413451) P3 4–6; [round 20](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7828636416) P3 4.

**Theorem and fixture tests (PRs 3, 7).**
- [round 8](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7826235804) P2 30, P3 29; [round 9](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7826417388) P3 16; [round 10](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7826609368) P3 8, 13, 14; [round 11](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7826789606) P3 2, 4; [round 12](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7826975708) P2 11, P3 2, 4, 6; [round 13](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7827203670) P3 8; [round 14](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7827431776) P3 3, 5; [round 15](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7827585530) P3 3; [round 18](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7828248639) P3 1.

**Wording (ruling 9: loose, but implies the intended condition).**
- [round 8](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7826235804) P2 22, 31, 32, P3 1; [round 10](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7826609368) P2 15; [round 11](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7826789606) P2 3, P3 1, 5; [round 12](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7826975708) P2 3, P3 1; [round 13](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7827203670) P3 1, 2; [round 14](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7827431776) P3 2, 4; [round 17](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7828010126) P2 1, P3 4, 8; [round 18](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7828248639) P3 2; [round 19](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7828413451) P3 2, 3; [round 20](https://github.com/kim-em/lean-verified-c-compiler/pull/293#issuecomment-7828636416) P3 2, 3.
