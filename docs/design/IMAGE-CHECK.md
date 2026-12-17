# The AST-only image check and `CImplements.toImage` (milestone 14, split from #236)

Status: design note, for the coordinator's approval before any trusted
definition changes. Decision: `.decisions/resolved/79-issue-290-eta.md`
(79:b): this part of milestone 14 goes ahead of the rest of the FFI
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
   for every entry the environment can call, and the link premises, an
   `ImageGuarantee` for each call into the image.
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

In scope: sections 4–7 and the PR series of section 9.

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

PIE linking (#266) and the foreign `PT_TLS` reader are #290's items 2a
and 2b, separate PRs; this design does not wait for them, and its fixture
(section 7) links with the existing non-PIE profile. A `verified_extern`
image linked by Lake needs both, and #236's checked Lake link profile.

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
    idles (`envIdle`). `toImage` uses it to discharge `compile_safe`'s
    premise for every source execution.
  - Its **totality part** has the environment-progress premise: between
    control passing to the environment and its next event that returns
    control or ends the process, the environment takes finitely many
    steps; and each pending operation (an external call or an
    inline-assembly block) makes finitely many callbacks and takes
    finitely many environment turns in all, so it reaches its return to
    the units or a process end provided every callback returns. Time in
    callbacks into the units is not the environment's.
- **`C.CImplements units E sym spec`**: for an environment `E` and a
  relation on arguments, result and shared memory before and after; it
  covers the call from the waiting state, parameter binding included,
  and the scalar admission condition (a legal placement for every
  parameter after the event's operations and decoding).
- **`C.CImplementsFrom`** with **`StartupEstablishes`**: the
  invariant-relative form over a private-state invariant `Inv`.

## 4. `ImageGuarantee` and `toImage` (#239's `ImageGuarantee`, #240)

`ImageGuarantee` is what `CImplements` means for the loaded image. It
covers every call to `sym` reached from a matching startup
(`ImageStart`) through a prefix with no contract violation by the
environment, where the call's entry state is related to the source
call's by the boundary relation (`Abi.EvMatch`, decision 50). For such a
call, under the environment-progress premise, the image does one of four
things:
- returns as specified;
- ends the process as the specification permits;
- ends in a witnessed stack-exhaustion fault (*Finite stack*). A
  stack-bound certificate discharges it only together with an entry
  headroom premise: a foreign caller may enter at any ABI-aligned stack
  pointer whose return slot fits (`docs/TARGET-SEMANTICS.md`), so the
  premise bounds the headroom at entry and accounts for foreign stack
  use before any nested callback;
- meets a contract violation by the environment during the call
  (`envBad`), which ends the guarantee, not necessarily the execution.

The memory at `retOut` is part of the matched events, from lifting
restriction 10 (#36) with the boundary relation's memory snapshots
(decision 61:a), so there is no separate statement conjunct. The
snapshot does not cover what the environment does after the last
top-level return; top-level environment steps (FOLLOWUP-7) are #36's
full lift, of which `toImage` needs only the snapshot part.

**Premises.** The link premises `SafeStatement` takes:
- `LinkedFrom`, which the image check establishes (section 6);
- footprint coverage: the loaded footprint, the runtime stack and
  relocated addresses included, lies in `E.imageArea`. A file check
  cannot establish it for an arbitrary `E`, so it stays an explicit
  premise, discharged by constructing `E.imageArea` from the loaded
  layout and proving coverage separately;
- the source link's well-formedness (`C.Linked.WF`), which the compiler
  checks on the units;
- `Open.LinkLoaded`, the loader assumption, which stays trusted.

Its safety premise is the one `compile_safe` needs: every source
execution from every matching start is free of undefined behaviour. It
has two parts:
- **startup**: `StartupOK` for every matching startup, proved on its own
  (for example by evaluation on the units' initialisers);
- **calls**: derived from the `CImplements` proofs when `E` admits a
  call only to a symbol with a proof, only with arguments and a shared
  entry state that satisfy its precondition, and with the scalar
  admission condition, at every reachable top-level and nested entry.
  `E` admits a call through `EnvSpec.topLevel` with no external call
  pending, and as a callback while something is pending, through every
  `ContractOK` path: a pending external call's `Contract.allowed`, and a
  pending inline-assembly block that may touch memory (`asmMemory`),
  whose `AsmContract` admits callbacks through `asmRespOK`. The premise
  is that every contract that permits a callback into a proved symbol
  requires that proof's precondition, and that none permits a callback
  into an unproved one. Until milestone 9's inline-assembly lowering
  has its boundary cases, `toImage` rejects bound units with such
  blocks (a hypothesis that the units have none).

Machine-stack headroom is a separate condition (above).

**The call-local refinement theorem** is a new obligation (#240).
`compile_safe` and `compile_refines` match whole-image behaviours from
startup, not continuations from a particular call-entry pair, and two
executions can share an ABI prefix and entry snapshot while differing in
private state. The theorem says that from every entry pair that the
boundary relation relates and that a continuation invariant relates, the
image's continuation refines the source's continuation from that entry.
The boundary relation covers the ABI prefix and the shared snapshot
only; the continuation invariant relates private state (statics) and
pending frames. It is established at every covered entry from
`ImageStart`, by the whole-image simulation up to that entry, not
assumed from the boundary relation alone. The theorem also carries the
environment-progress premise to the source side.

**The invariant-relative form**, for proofs by `CImplementsFrom`: from
`StartupEstablishes` and every admitted entry's preservation of the
common `Inv` (top-level and nested entries alike), and from either the
environment's unreachability of the storage `Inv` depends on (no
address of it escapes) or a proof that every environment transition
between entries preserves or re-establishes `Inv` (the top-level
`envStep` turns after a call returns, the pending-call steps before a
callback, and the memory operations each `callIn` and callback entry
carries), it derives the call-safety premise and the image guarantee.
A function whose safety depends on a private divisor set by an earlier
call keeps its proof at the image.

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
  location's logical path is the canonical identity of a file the record
  shows was read, under a system root of the manifest. This is a
  function of the frozen literal alone, so it replays exactly. Its
  limitation is `#line`: a user file can give a definition a system
  header's presumed name, and it is then classified as system: pruned if
  unused (it is then in neither the proved units nor the image, so a
  caller that expects it fails to link), and given the system-header
  profile exemptions (which select what the intake accepts, each
  compiled by the verified backend). Both change which program is
  proved, not the guarantee about it, and the consumer proves about the
  post-intake unit it can inspect. The documented limitation is removed
  by the origins below.
- **With per-definition origins** (lcf#200, at the later repin to the
  frontend commit that completes milestone 16): pruning is keyed by the
  origins the frozen AST carries, and a definition is pruned only when
  all its origins are system occurrences, as #236 owns for the source
  path. The interim rule is then removed.

**Checks.** `frontendSlice`'s checks are listed. Those that the AST and
the intake inputs suffice for are run by every AST-only entry and by
replay, each at the stage the source path runs it (before or after
pruning). The others need source text, tokens or the preprocessor (GNU
case ranges are refused from the preprocessed text). They protect the
correspondence between source and AST, which for a frozen unit is
outside the theorem; until the frontend's pinned elaboration records the
source facts they need (lcf#200's `elaboratePinned`), the frozen path
does not run them, so it can accept a unit the source path refuses.
That gap affects only the parity exit (#236), not this guarantee.

**Well-typedness.** Every public entry point that takes a frozen AST,
and the image check's replay, checks it with the frontend's `WellTyped`
checker first, as the driver does after elaboration, and checks the
pruned unit again, since `compileProgram` alone accepts ASTs that
describe no valid C program.

**The unit record.** It names the AST by its hash, and records the
intake inputs, the effective code-generation settings (code model,
visibility, per-function and per-data sections, optimisation level) and
the unit tag. `compileProgram` takes a tag that determines internal
symbols and placement anchors, which `-c` derives from the resolved
physical path; the frozen path derives it from the logical root and
path instead, so a frozen artifact replays in another checkout. A
logical root name is not link-wide unique, nor is a package name, so
the tag also includes a replayable namespace unique among the linked
inputs (the package name with its manifest's digest); duplicates are a
link error naming both.

Exit: the API on a scalar fixture and on a unit that includes the pinned
`lean.h` (pruned to what it uses), a link test of two separately
compiled units with the same package name, root name and relative path,
and a test that the classification of a replayed unit equals the
original's.

## 6. The AST-only image check

`lean-cc --check-image` (`Driver/CheckImage.lean`) accepts unit records
of the frozen path alongside today's source records. For each frozen
record it replays compilation from the recorded AST and intake inputs,
never by re-elaborating source:
- it recomputes the digest from a versioned encoding of the exact AST
  and intake inputs it replays, and compares it with the unit record
  and with the identity the proof names. Digest equality is only a
  lookup: different ASTs could share a digest, so the checker also
  compares the canonical encodings of the replayed AST and its intake
  inputs with the proof's exactly;
- the effective settings are theorem inputs too (`-fvisibility=` changes
  `srcOf` and which symbols the environment can reach), so the proof
  names the unit's configuration as well as its AST, and the checker
  compares both with the replay inputs;
- a mismatch is rejected even when the image bytes match, since two ASTs
  can differ in an unused declaration and still give identical code.

It then runs the existing image check against the replayed units, which
establishes `LinkedFrom`.

**Proof identity.** The check reads which units a proof is about from a
certificate the consumer supplies (the bound theorem's units argument
and configuration, as `verified_extern`'s image check extracts them);
this repository defines the identity encoding and the comparison, and
the consumer's reader supplies the identity. That is the cross-repo
interface with `verified_extern` (its milestone 8): a versioned encoding
of (AST, intake inputs, configuration), exported from `VerifiedCC`.

Exit: the check accepts a frozen fixture's image and rejects, with a
message naming the unit: a changed AST with identical bytes (an unused
declaration added), changed intake inputs, a changed setting, a digest
collision simulated by a substituted record, and a duplicate tag.

## 7. The loaded-call fixture

One linked fixture from a frozen unit discharges `toImage`'s premises
together (startup, footprint coverage and the boundary relation) for an
admitted call in a loaded image and transfers a memory postcondition
through a matching return, following the loaded-call witnesses of
`docs/TRUST.md` (`cc_premises`, `cc_call_return`), with the image
checked by the AST-only check. It links with today's non-PIE profile
through `lean-cc`.

## 8. Dependencies

| Needs | For |
|---|---|
| #239 (TRUSTED: `C.CallInTotal`, `CImplements`, `ImageGuarantee`) | everything; `ImageGuarantee` is designed here, the rest in #236's first exit |
| #237 (memory-aware contracts) | #239, as its issue states |
| #36, the restriction-10 lift with the boundary relation's snapshots (decision 61:a) | the memory facts after `retOut` |
| decision 50's boundary relation (#230 merged; PR C, #284) | the boundary relation `toImage` states |
| the lvcc CFrontend repin PR (to be opened; published frontend `main`, `521a0a90`, with the `LeanCFrontend` rename) | sections 5–7: the frozen AST is a `LeanCFrontend.Ast.Program` from `include_c` |
| intake prerequisites for `lean.h` (`void *` and pointer conversions, #221; string-literal arrays, #226; the others #236 lists) | section 5's `lean.h` fixture only; the scalar fixture needs none |

Not needed: lcf#200's outstanding deliverables (`elaboratePinned`, the
occurrence list with origins, the sidecar resolver), #215, PIE (#266),
the foreign `PT_TLS` reader, and the Lake integration. Each is needed by
#236's later exits or by a Lake-linked `verified_extern` image, not by
this part.

## 9. PR series for implementation

Each PR has its own Codex rounds. `Correctness.lean` statement text waits
for Kim's review.

1. **TRUSTED: `ImageGuarantee`** with #239's statements, if #239 has not
   landed, in `VerifiedCCSpec`; statement only.
2. **#36's snapshot part**: the memory at `retOut` in the matched
   events, through the IRs and the target, with its refinement proofs.
3. **The call-local refinement theorem** (#240, part 1), with its
   continuation invariant established from `ImageStart`.
4. **`CImplements.toImage`** (#240), both forms; standard axioms and the
   independent-kernel check.
5. **The frozen-AST compile API** (#242): the library entry and
   `lean-cc` mode, the intake inputs with the interim classification,
   `WellTyped` checks, the unit record and tag. It
   needs the CFrontend repin.
6. **The AST-only image check**: frozen records in `--check-image`, the
   identity encoding exported for consumers, and the rejection tests.
7. **The loaded-call fixture** (section 7).

PRs 1–4 and 5–6 are independent chains; 7 needs both.

## 10. Open for the implementing PRs

- PR 5: the encoding of the intake inputs and the versioning of the
  record format.
- PR 6: the certificate format the consumer's reader supplies.
- PR 7: the fixture's environment and contract.
