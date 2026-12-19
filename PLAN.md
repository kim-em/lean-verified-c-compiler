# lean-verified-c-compiler: a verified optimising C compiler in Lean 4

## Goal

Build an optimising compiler from C to x86-64 Linux (System V ABI, ELF),
written in Lean 4, with two machine-checked main theorems:

1. **Refinement.** For every environment that satisfies the stated
   contracts, every observable behaviour of the generated code is allowed
   by the C program. The C program is defined by a formal C semantics, and
   the generated code by Kraken's x86-64 semantics lifted to linked
   programs. If the C program has no undefined behaviour in that
   environment, this is plain behaviour inclusion. If it does, the
   generated code may deviate only after a trace prefix at which some
   source execution reaches undefined behaviour.
2. **Totality.** Compilation is a pure function from the frontend's
   accepted AST to a named artifact. It succeeds on every translation unit
   that satisfies `WellTyped` and a list of named, independently decidable
   source predicates.

There is no fallback path that would hide a failure.

The compiler also has to be good:
- it compiles real C code, including whole libraries and build systems;
- it interoperates with GCC-compiled code at the ABI level, and the
  theorem covers linking with such code under explicit contracts;
- its generated code meets a measured performance target relative to GCC.

## Components

The ends of the pipeline are separate libraries. This repository contains
everything between them, plus the formal C semantics, the linked-program
target semantics and the proofs.

| Library | Provides | Status in the proof |
|---|---|---|
| `github.com/kim-em/lean-c-frontend` | preprocessing, parsing and elaboration into a typed AST with every conversion and every sequencing constraint explicit; a checked `WellTyped` judgement; an executable reference interpreter | trusted for elaboration; `WellTyped` is a premise |
| `github.com/kim-em/lean-hardware-float` | bit-exact binary32/64 arithmetic, its C (Annex F) view, and its theory | shared by both semantics |
| `github.com/kim-em/lean-verified-asm` | verified building blocks (frames, calls, varargs, block operations, jump tables, builtins, atomics, TLS), the link model, an encoder proved against a decoder, a verified peephole pass, and printing and object output | proved, except printing and ELF loading |
| `github.com/AeneasVerif/kraken` | x86-64 instruction semantics | trusted, and differentially fuzzed against Intel SDE |

The pipeline is: frontend → this compiler → the asm library's building
blocks, peephole pass, encoder and output → link with `gcc`/`ld`.

**The specification** lives in its own library, `VerifiedCCSpec`, in this
repository. It holds the C semantics and behaviours, the target model
(one instance per target, x86-64 first), the intake's acceptance
predicates, the object interface and the statements of the main
theorems, stated for an arbitrary compiler. It imports nothing from the
compiler, the proofs or the driver (checked by
`scripts/spec-imports.sh`); the compiler imports it and proves the
statements of itself. Once it stabilises, it moves to its own
repository.

Interfaces follow the companion plans. The frontend's `docs/INTERFACE.md`
says who supplies symbol names, fresh identifiers, linkage, sections,
layouts and static data. The asm library's *Integration with the compiler
core* section adds that the core and the asm library share one argument
classifier and one frame-layout contract. The adapters from the
companions' public types live in this repository, and are proved.

**Downstream consumers.** Two repositories build on this one and on
`lean-c-frontend`, for C bound to Lean declarations by `@[extern]`:
`lean-ffi-proofs` (Lean's object model and runtime contracts) and
`verified_extern` (the attribute and its Lake facet). Nothing in this
repository knows about Lean's object model or `lean.h`. What they consume
is generic: memory-aware contracts, contract libraries, C function
specifications with their image-level corollary, a compile-a-frozen-AST
API and Lean-toolchain compatibility (milestone 14).

**Shared decisions.** `docs/PROFILE.md` records one versioned target
profile, agreed with the companions. Each decision has a single owning
repository:
- **Floating point:**
  - the C dialect, and the MXCSR control bits at their default
    whenever compiled code has control (foreign code may change and
    restore them, as the psABI allows), as a premise on concrete
    executions;
  - which NaN bits each producing operation may yield, preserved
    unchanged through stores, `memcpy` and `signbit`;
  - the distinction between ordinary C's undefined out-of-range
    conversion and Annex F's behaviour;
  - the floating-point obligations on external calls.
- **Atomics and TLS:**
  - lock-free sizes, alignment and CPU features (`CX16`);
  - the helper ABI for operations that are not lock-free (`libatomic`
    entry points);
  - the TLS access models used for each code model and binding.
- **ABI and stack:**
  - the shared classifier, red-zone use and the frame-layout contract;
  - stack marks for VLAs, and function-lifetime `alloca`. An `alloca`
    made after a VLA mark survives leaving the VLA's scope.

## Ground rules

- **Licence:** Apache-2.0. Add `LICENSE` (the full Apache License 2.0
  text) and a `NOTICE` file with copyright "Lean FRO, LLC" in the first commit. Every file
  in this repository is original work. Third-party material is fetched,
  never committed, and dependencies keep their own notices.
- **Sources.** Work only from this plan and the sources recorded in
  `docs/SOURCES.md`. It starts with:
  - **Standards:**
    - the ISO C standards: N1570 for C11, and the C17 and C23 final
      drafts;
    - ISO/IEC TS 6010, the chosen pointer-provenance model;
    - the System V AMD64 psABI and its TLS supplement;
    - the ELF gABI;
    - the Intel SDM, IEEE 754-2019 and the DWARF 5 specification;
    - the documentation and public interfaces of the companion libraries
      and Kraken.
  - **Methods:**
    - Plotkin, *A Structural Approach to Operational Semantics*;
    - Cytron, Ferrante, Rosen, Wegman and Zadeck, *Efficiently Computing
      Static Single Assignment Form and the Control Dependence Graph*;
    - George and Appel, *Iterated Register Coalescing*.
  - **Textbooks:**
    - Appel, *Modern Compiler Implementation*;
    - Muchnick, *Advanced Compiler Design and Implementation*;
    - Cooper and Torczon, *Engineering a Compiler*;
    - Rastello and Bouchez Tichadou (eds.), *SSA-based Compiler Design*.

  **Adding sources.** Add a further work only for a stated design
  question, by recording its edition, the sections used and the purpose in
  `docs/SOURCES.md`, reviewed like code. Screen individual WG14 papers and
  textbook chapters too, since a standards paper can describe another
  implementation in detail.

  **Excluded.** Do not use any publication whose primary subject is an
  existing verified C compiler, its memory models, or systems derived from
  it. Do not read, translate or adapt the source code or proof scripts of
  any existing C compiler, verified compiler, formal C semantics, or port
  of one. Do not run any other verified C compiler or inspect its output.
  Design the intermediate languages, passes and proof architecture from
  the requirements in this plan.

  **Implementer inputs.** Implementers' inputs are this plan, the recorded
  sources, the companion repositories and this repository. Comparison
  notes, tests or fixtures from any earlier compiler, generated artifacts
  from one, and agent context from other projects are never inputs.
- **Language and dependencies:** Lean 4 and Lake, with Lean core, `Std`
  and the four libraries above. No Mathlib.
  - **Toolchain: the one in `lean-toolchain`.** All four repositories
    (`lean-c-frontend`, `lean-verified-asm`, `lean-x86-float`,
    `lean-verified-c-compiler`) and Kraken use this same toolchain, so
    everything builds in one process.
    (2026-12-18: corrected per ledger 81.)
    - Take Kraken from the `kim-em/kraken` fork at the commit pinned in
      `lake-manifest.json`. Once upstream Kraken `main` is on this
      toolchain or later, switch back to upstream `main`.
      (2026-12-18: corrected per ledger 81.)
    - Bump the toolchain only for all four repositories and Kraken at
      once.
    - Record the pin in `docs/TOOLCHAIN.md`, and pin the whole dependency
      graph by commit.
  - Definitions the compiler runs are executable, and the compiler is a
    native executable.
- **Proofs:**
  - No `sorry` and no `axiom`.
  - Both main theorems' `#print axioms` show only `propext`,
    `Classical.choice` and `Quot.sound`, and CI enforces this.
  - No project-supplied `@[extern]` or `@[implemented_by]` on anything
    either theorem depends on.
  - **Native code audit:** Lean core's own primitives, such as the
    fixed-width integer operations, have native implementations.
    `docs/TRUST.md` inventories every native primitive reachable from the
    compiler executable's dependency closure.
  - **Independent kernel:** CI exports the full declaration closure of both
    theorems and checks it with at least one independent kernel
    implementation (`nanoda` or `lean4lean`), as well as Lean's own. That
    closure covers definitions, inductives, axioms and the statements
    themselves.
    Note (2026-12-17): v4.38.0-rc1 stopped bundling nanoda/lean4lean
    (lean4#16903, temporary, pending the kernel renovation). Until they are
    re-bundled, the independent checkers are con-leche and con-ron, both run
    by scripts/kernel-check.sh.
- **No fuel and no iteration caps.** Nothing the compiler runs is bounded
  by fuel or by an iteration limit. Iterative algorithms terminate by
  well-founded recursion:
  - dataflow solvers on lattice height, over a finite domain;
  - worklists by a progress measure that also covers pops which change
    nothing;
  - allocators on an explicit measure.
  Otherwise totality would mean only "succeeds unless the fuel runs out".
- **Licence manifest.** From milestone 1, `tests/MANIFEST` records, for
  every fetched third-party input, its upstream revision, the files
  selected, a checksum, evidence of its licence, and what CI redistributes.
  Third-party inputs include programs, test suites, benchmarks, generators
  and their runtime headers. Specific constraints:
  - **Redis:** only releases up to 7.2, which are BSD-3-Clause. Later
    releases changed their terms.
  - **CoreMark:** Apache-2.0 code under EEMBC's trademark agreement.
    Published CoreMark scores must come from an unmodified copy following
    its run and reporting rules.
  - **Embench-IoT:** licences are mixed per workload and support file,
    including GPL-family code. Record each workload selected.
  - **c-testsuite:** licences are mixed per test, including LGPL tests.
    Record the origin of each test selected.
  - **Retained test cases:** keep the provenance of minimised regression
    cases derived from third-party programs.
- **CI.** Set it up in milestone 1, before other work:
  - `.github/workflows/ci.yml`, as defined on `main`, is triggered by
    pushes to `main` and by manual dispatch, so pushes to PR branches do
    not run it; PRs are gated locally before merge. It runs on
    `ubuntu-latest` (x86-64).
    (2026-12-18: corrected per ledger 81.)
    It installs elan from `lean-toolchain`,
    caches `~/.elan` and `.lake` keyed on the toolchain and
    `lake-manifest.json`, runs `lake build` and the whole test suite, and
    runs the audit for forbidden constructs (`sorry`, `axiom`, `@[extern]`,
    `@[implemented_by]`).
    It also checks both main theorems' axioms. Benchmarks run
    nightly on the pinned machine, not on shared runners.
  - Dependencies are fetched from their public GitHub repositories at the
    commits pinned in `lake-manifest.json`, never through local paths.
    Bumping a dependency is an ordinary commit that CI checks.
  - A scheduled nightly workflow runs the long jobs (large random test
    ranges, sweeps and benchmarks).
  - Third-party test inputs are fetched by the workflow at pinned versions
    with checksums, and cached.
  - Main is always green: a red CI run on main is fixed before any other
    work. `README.md` shows the CI status badge.
- **Working practice.**
  - Work on topic branches. Never push directly to `main`.
  - **Questions for the human go through the `decisions-ledger` skill.**
    This covers every decision or question that needs the human,
    including every Kraken PR offer and every `needs-human-review` PR. Use
    the skill's numbered decision files and its end-of-turn list, and
    don't ask questions inline. Never block on an answer: carry on with
    other work, and act on the answer when it comes.
  - **Use subagents freely.** Run independent pieces of work in
    parallel: separate proofs, test harnesses, instruction families,
    language features, and investigations.
    - Give each subagent its own git worktree and branch, and a precise
      brief.
    - Subagents follow every rule in this plan, including the provenance
      rules, and their briefs must say so.
    - Subagents don't open or merge PRs on `main`, and don't touch other
      repositories. You integrate their work, and it goes through the
      normal CI, Codex review and merge process.
  - Open a PR at each significant point: the end of a milestone, or a
    substantial coherent part of one. PR size is not a concern.
  - **Second opinion from Codex.** Once CI is green, get an independent
    review from Codex using the `gpt-6.2-sol` model, run from the
    repository root on the PR branch:

    ```bash
    git fetch origin main
    codex review \
      -c model=global.openai.gpt-6.2-sol \
      -c model_reasoning_effort=high \
      "Review the changes on this branch relative to origin/main \
       (git diff origin/main...HEAD). Look for correctness bugs, proofs \
       that are unsound or vacuous (for example, false or unused \
       hypotheses, or statements weaker than PLAN.md requires), tests \
       that cannot fail, and departures from PLAN.md. List each finding \
       with its severity and file:line." \
      > /tmp/codex-review-$(git rev-parse --short HEAD).md 2>/dev/null
    ```

    - `codex review` prints the final review on stdout. Stderr is its
      working transcript; discard it, or keep it when debugging.
    - Don't combine `--base` with a prompt; the CLI rejects that, which
      is why the prompt names the diff itself.
    - Large PRs take a while, so allow up to an hour.
  - Post the review verbatim as a PR comment, headed with the commit it
    reviewed: `gh pr comment <PR> --body-file <file>`.
  - Address every finding, with a fix or with a reasoned reply in the PR.
    If the fixes are substantial, run the review again on the new head.
  - Then squash-merge the PR yourself (`gh pr merge --squash`), and
    continue.
  - **Changes that wait for the human** instead of being merged by you:
    changes to this `PLAN.md`, and to the trusted base: `docs/C-SEMANTICS.md`,
    `docs/TARGET-SEMANTICS.md`, `docs/TRUST.md`, the definitions they
    describe, and the statements of the main theorems. This is the
    per-slice review gate. Label such a PR
    `needs-human-review`, and carry on with other work meanwhile.
  - **Interface changes across repositories** land in the producing
    repository first. Each consumer then updates its pinned commit in a
    separate PR.

## Provenance statement

The author of this plan is familiar with CompCert. The implementers work
only from this plan and the sources it records, and they do not consult
CompCert. We believe the resulting compiler is clearly independent of
CompCert.

It differs from CompCert 3.17 in substance:
- **Target semantics.** The theorem ends at Kraken's flat, byte-addressed
  x86-64 semantics, lifted to linked programs, rather than at an
  abstract-memory assembly language. These are all inside the proof:
  - the bridge from C's memory model to flat memory;
  - the finite stack;
  - relocations with their range bounds;
  - the GOT, PLT and TLS.
- **Below the compiler.** Frames, calls, varargs and builtins are proved
  building blocks rather than an unverified expansion after the proof. The
  assembler's output is checked rather than trusted.
- **Totality** is a main theorem. CompCert's theorem assumes that
  compilation succeeds.
- **Aggregates.** Struct and union passing is lowered to the ABI inside
  the proof, not emulated outside it.
- **Foreign code.** The separate-compilation theorem covers linking with
  any ABI-conforming code that satisfies explicit contracts, including
  GCC output, not only units produced by this compiler.
- **Scope.** The proof covers thread-local storage, C11 atomics with a
  concurrency theorem for the supported orders, and variable-length
  arrays.
- **Compiler design.** The design differs in several ways:
  - intermediate languages whose operands are intrinsically typed, and
    whose admissible operations are restricted by construction;
  - an SSA middle end;
  - a register allocator proved correct rather than validated;
  - instruction selection from individually proved rewrite rules.
- **Checking.** The main theorems are rechecked by an independent kernel.

The similarities are limited to what ISO C, the psABI, ELF and the
standard compiler literature fix: the language's semantics, the calling
convention, the object format, and the standard repertoire of
optimisations.

## The source semantics

Define a relational semantics for the frontend's elaborated AST that is
faithful to C on this target. It is part of the trusted base, so it must be
readable. `docs/C-SEMANTICS.md` explains every design choice, with
citations to the standard's clauses.

Requirements:
- **Behaviours.** A program either terminates with an exit status and a
  finite trace, or diverges with a finite or infinite trace, or reaches
  undefined behaviour after some trace prefix.
  - Traces consist of these events:
    - calls to external functions and returns from them, with arguments
      and results as ABI-level values;
    - calls into the unit from outside, and returns from them;
    - volatile accesses, each with its address, width and value;
    - inline-assembly blocks (see *Language scope*).
  - `exit` and returning from `main` are the termination events. `abort`,
    `atexit` handlers and stdio flushing at exit are specified by the
    external-function contracts.
- **Open semantics.** Define the semantics of one translation unit
  interacting with an environment. The environment can:
  - respond to external calls;
  - call into the unit, including as callbacks during an external call;
  - read and write shared memory that has been exposed to it. Exposure
    happens through exported symbols, escaped pointers, or memory reachable
    from either.

  The whole-program semantics is linking plus closing. Linking makes calls
  between linked units internal, so they disappear from the trace, and the
  definition says exactly how. Specify these too:
  - symbol compatibility;
  - tentative definitions;
  - visibility and interposition;
  - the startup state.

  Build all of this from the first slice. Retrofitting an open semantics
  onto a closed-program proof is very expensive.
- **Nondeterminism.** Unspecified evaluation order is nondeterministic, as
  given by the AST's sequencing information. Unsequenced conflicting
  accesses are undefined.
  - Exception (decision 26, 2026-12-16): the order of the volatile
    accesses within a single volatile read-modify-write (`v += w`, `v++`,
    `v--`) is fixed to GCC's, recorded in `docs/C-SEMANTICS.md`.
  - Direction principle (decision 72, 2026-12-17): `Allowed` must match
    C17; σ_gcc must satisfy `Allowed`; no proof may rely on determinism
    (docs/design/CHOICE-ORACLE.md).
  - NaN payloads are chosen at the producing operation, as
    `lean-hardware-float`'s C view allows. They are then preserved exactly.
  - Payload freedom justifies reordering the operands of commutative
    floating-point operations. It does not justify reordering side effects
    or ignoring exceptions.
- **Undefined behaviour must be justified.** Every case of undefined
  behaviour in the semantics cites the clause of the standard that makes
  it undefined, or is listed as an explicit restriction of the supported
  source domain. Extra UB weakens the theorem silently, so it is reviewed
  like a change to the theorem.
- **Memory.**
  - Objects are blocks with provenance and a byte-level representation.
    The representation supports `unsigned char` access, `memcpy`, unions
    and indeterminate bytes.
  - **Provenance follows ISO/IEC TS 6010**, so pointer-to-integer casts
    expose provenance. Choose the details together with the bridge to flat
    memory (see *The memory bridge*), so that the planned optimisations are
    sound.
  - **Uninitialised reads.** Choose a concrete rule, document it, and
    justify it against the standard. For example, an indeterminate value
    is undefined to use except through character types.
  - **Effective types.** Decide, and document, whether the semantics
    enforces the effective-type rules. If it doesn't, the compiler must
    not exploit type-based aliasing.
- **Floats:** every `float`/`double` operation is `lean-hardware-float`'s C view
  of it.
- **External functions.** Each external function is specified by a
  contract relating it to a source-level specification. A contract can
  state:
  - its effect on any memory exposed to the environment, including
    exported globals it was never given a pointer to;
  - callbacks into the unit;
  - allocation and deallocation;
  - observable I/O;
  - non-return (`exit`, `abort`, `longjmp`-free divergence).

  The environment's permitted responses, during a call and at the top
  level, may depend on the bytes of shared memory when control passes to
  it, not only on the trace: `strlen`'s result, or a reference-count
  decrement that frees at zero. Unshared memory stays invisible to the
  memory arguments of external-call and top-level contracts (exceptions:
  past return snapshots until #699, and `AsmContract.pre`, which still
  receives `Mem.envView`), so the compiler keeps its freedom over it, as far as the
  shared bytes do not depend on it (a fragment of a revealed pointer to
  unshared storage, *Memory-aware contracts* in milestone 14).
  The goal is one contract format shared with the frontend
  interpreter's libc model; unifying the two is follow-up work (a
  cross-repository proposal, `docs/C-SEMANTICS.md`). Milestone 14
  consumes this compiler's own format and does not wait for it.
  Until then the interpreter results below are stated for programs
  whose external calls are only the `dt_*` test adapter's, or under a
  stated correspondence between the interpreter's libc model and the
  relational `EnvSpec` for the calls used. Contracts come in **contract libraries**: the contracts of the
  functions a header declares, each checked against that header's
  declaration, combined into an environment with disjoint symbols.
- **The reference interpreter is the frontend's.** The frontend provides
  `LeanCFrontend.Interp`, which has bounded all-orders exploration and UB
  detection. Prove two results in this repository:
  - **Soundness.** Every termination or UB witness it reports is permitted
    by the relational semantics. `unsupported` and `out-of-fuel` are
    interpreter statuses, and carry no claim.
  - **Bounded adequacy.** Within a stated exploration bound, every
    supported finite derivation is found.
  - **Observational uniqueness.** For a fixed environment, the program
    has a unique observation if the interpreter shows it is defined and
    every explored order gives the same observation.

  Exact equality with compiled output is then required only for programs
  whose observation is unique. Elsewhere, compiled output must be a member
  of the set of permitted results.
- **Validation.**
  - Test the semantics against the examples in the standard, and against
    GCC on the test corpora.
  - **Mutation testing of the semantics.** Inject deliberate bugs into
    the semantics and the target lifting, one at a time, and check that
    the test suite catches each.
  - **An independent witness.** Use Cerberus, run as a binary only, as a
    differential witness on a documented overlap of small UB-probing
    programs. Pin its dialect, implementation choices, provenance mode and
    exploration bounds. Distinguish these results:
    - some execution reaches UB;
    - every execution reaches UB;
    - unsupported input;
    - search exhausted.

    It is neither a unique oracle nor an adjudicator. Investigate each
    disagreement and record the outcome. Check and record its licence
    before use.

## The target semantics

The target is Kraken's x86-64 instruction semantics, lifted to linked
programs using the asm library's link model. The lifting covers:
- code, `.data`/`.rodata`/`.bss`, TLS blocks, the GOT and PLT;
- the symbol table and preemption;
- explicit loader assumptions: the mapping, its permissions, and a stack
  region with a guard page.

External calls follow the System V ABI and produce the same trace events
as the source semantics.

**Requirements on the lifting:**
- **All machine choices.** Kraken leaves some results architecturally
  undefined, for example some flags. Define a traced transition relation
  that handles every Kraken effect, and quantifies over *all* machine
  choices. Access-permission requests are checked against the stated
  mapping, not discharged unconditionally. Faults are distinct from
  unsupported instructions. Prove refinement for every choice, or prove
  the choices the compiler doesn't constrain observationally irrelevant.
  Rule out infinite target stuttering and unexpected stuck states.
- **Finite stack.** Stack exhaustion is a target behaviour, but only when
  witnessed: an actual stack access or probe that hits the guard page
  under the stated mapping. The refinement theorem allows a target trace
  to end in such a fault only after a prefix that matches a source trace.
  Separately, prove a stack-bound certificate for programs where one can
  be inferred. Such programs have no unbounded recursion, and every VLA
  and `alloca` has a bounded size. The certificate discharges the
  exhaustion case for them. Address-space exhaustion, heap allocation
  failure and alignment are covered by the external contracts and the
  loader assumptions. Record all of this in `docs/TRUST.md`.
- **Volatile accesses.** Each volatile access is an event with its
  address, width and value. The compiler emits a checked correspondence
  from each volatile event to the instruction and PC that performs it,
  which survives the peephole pass and relocation. Ordinary and volatile
  accesses can use identical instructions, so this can't be recovered
  from the bytes alone.

Keep the lifting small, and document it in `docs/TARGET-SEMANTICS.md`.
Put it in the Kraken fork or the asm library where it fits. Kraken changes follow `lean-verified-asm`'s *Working with Kraken*
rules: they live on the project's Kraken fork, agents never act on the
upstream repository, and complete changes are offered to the human as
proposed upstream PRs.

## The memory bridge

The hardest proof is the step from blocks with provenance to Kraken's flat
memory. A simulation has to map blocks to addresses and stack frames to
the machine stack, under finite memory, with pointer–integer casts and the
optimisations below. Pointers in trace events are related through the
current address map. Treat this as the central design problem.

**Requirements:**
- Exposed addresses must stay stable for the object's lifetime.
- Addresses of dead objects may be reused.
- Mapped ranges must not wrap around the address space.
- One-past-the-end pointers must be representable.
- Pointer copies through bytes must preserve provenance as TS 6010
  specifies.
- Optimisations that move or remove allocations stay sound.

**Spike first.** Before freezing `docs/C-SEMANTICS.md`, prove one toy pass
end to end down to Kraken: constant propagation over a tiny language with
pointers, pointer–integer casts and calls. The spike must exercise:
- returning an exposed `uintptr_t`;
- copying a pointer through bytes;
- reusing a dead stack slot;
- re-entering the unit through a callback;
- observable NaN bits.

Use the spike to fix the memory model and the uninitialised-read rule.

## The correctness theorems

State both in `VerifiedCCSpec/Correctness.lean`, in a form a reader can audit without
reading the proofs. Every constant the statements depend on is reachable
from `docs/C-SEMANTICS.md` and `docs/TARGET-SEMANTICS.md`. A CI script
lists that set of constants, and fails if it changes without a matching
change to the documentation.

1. **Refinement.**
   - **Environments:** the statements quantify over environments that
     satisfy the external contracts. Source and target are each related
     to a source-level specification of the environment. Calls, returns,
     callbacks, permitted memory effects, lifetimes and observable traces
     must match in both directions.
   - **Safety:** a source program is safe in an environment if *no*
     permitted source execution in that environment reaches UB. For safe
     programs, every target behaviour is a source behaviour.
   - **The version with undefined behaviour:** every target behaviour is
     either a source behaviour, or extends the trace prefix of a source
     execution that reaches UB, where that prefix matches the target's
     observations so far. If some source execution reaches UB with an
     empty trace, the guarantee is vacuous for that environment, and the
     documentation says so.
   - **Separate compilation, the primary form:** separately compiled and
     linked translation units refine linking their sources. More
     generally, linking compiled units with foreign components refines
     linking the sources with the foreign components' specifications.
     Foreign components must satisfy the ABI and a behavioural contract.
     GCC output qualifies when it meets its contract. A theorem about the
     *source* of a foreign object needs a separate premise relating that
     source to the object. The whole-program statement is a corollary.
   - **Linked bytes:** the theorem is about the bytes that are loaded.
     It covers instruction boundaries, data, symbols, relocations and
     resolved branch targets in the linked executable or shared object,
     after linker relaxation.
     - Each relocation expression actually used, `S + A − P`, is bounded,
       not just each symbol address.
     - The remaining linker and loader facts are listed in
       `docs/TRUST.md`.
   - **Concurrency:** for data-race-free programs using the supported
     atomics, the compiled program refines the source under two
     semantics. The source side is a precise C11-fragment memory model:
     sequentially consistent, release, acquire and relaxed orders (the
     pinned `lean.h` uses `memory_order_relaxed` in `lean_inc_ref_n`),
     fences, RMW operations, acquire-release RMWs included, and
     compare-exchange. The target side is a shared-memory
     x86-TSO semantics for Kraken, built on the Kraken fork. The proof must cover:
     - the supported orders, fences and RMWs, and their widths and
       alignment;
     - calls to atomic helpers;
     - preservation by every optimisation.
     Composing per-thread proofs alone is not enough.
2. **Totality.** Compilation is a pure transformation from the frontend's
   accepted AST to a precisely named artifact: the asm library's checked
   program for each translation unit. It succeeds for every translation
   unit that satisfies `WellTyped` and the named source predicates.
   - Each predicate is decidable, and checkable independently of the
     compiler. Examples: bounds on object sizes and on displacement
     arguments, and the inline-assembly admissibility conditions. No
     predicate may be equivalent to "the compiler succeeds".
   - Where a bound would depend on compiler decisions, such as frame
     sizes after spilling, the lowering is total instead. Oversized frames
     and offsets have a general lowering.
   - Constraints on final symbol distances, such as PLT entries within
     `rel32` reach, are premises on the link configuration, not on the
     source.
   - Toolchain failures are specified at their own boundaries:
     - driver I/O failures;
     - assembler rejection, which the asm library's checker rules out;
     - unresolved foreign symbols;
     - final placement;
     - host resource limits.

The trusted base is listed in `docs/TRUST.md`:
- the frontend's elaboration, and the external preprocessor when it is
  used;
- the C semantics, the target lifting and Kraken;
- the asm library's printer, and the linker and loader assumptions;
- the linker, the C library and the startup objects;
- the Lean kernel, the native compiler and runtime, and the inventory of
  native primitives;
- the driver;
- every external-function and inline-assembly contract.

## Language scope

The compiler accepts everything the frontend accepts, in slices (see
*Milestones*):
- C11/C17 and the frontend's C23 subset;
- structs, unions, bit-fields, varargs, `switch`/`goto`, VLAs and
  `alloca`;
- `_Thread_local`/`__thread`;
- `_Atomic` and the atomic builtins, with the concurrency theorem for
  data-race-free programs;
- the frontend's GNU extensions and builtins, including
  `__builtin_object_size`, `__builtin_dynamic_object_size` and the `__*_chk`
  builtins that `_FORTIFY_SOURCE` uses. Each must give correct object
  sizes, including the specified unknown-size results;
- `float _Complex` and `double _Complex` (from the frontend's milestone
  14): values are two consecutive parts aligned as the part. Multiplication
  and division follow Annex G as GCC applies it by default. The permitted
  results, including range handling, signed zeros, infinities and NaN
  payloads, are an entry in the shared target profile (`docs/PROFILE.md`)
  owned by `lean-c-frontend`. That agreed entry is a prerequisite for both
  the frontend's interpreter and this semantics, so they use the same rule.
  It is validated against a GCC build, target and flags pinned for this
  purpose in `docs/TOOLCHAIN.md`.
  - Temporary exception (decision 40, 2026-12-16): until
    kim-em/lean-c-frontend#145 lands, the semantics follows GCC 14 where
    the profile entry differs (the `cdiv64` boundary cases), with
    `tests/complex-gcc` as the evidence. Once it lands, both sides follow
    the corrected entry.

Each builtin has a semantics and is covered by the theorem, including the
overflow-checking and atomic builtins, `bswap`, `clz`/`ctz`, `sqrt`,
`fmin`/`fmax`, block copies and the volatile helpers.

**Inline assembly**, GNU extended `asm`, is a late slice:
- the frontend parses it, with operands, constraints and clobbers, and
  file-scope basic `asm`;
- the compiler supports a documented subset of constraints;
- the theorem treats each block as an external event with a trusted,
  explicit contract: its outputs, inputs, clobbers, and effects on memory
  and control flow;
- the admissibility premise covers whether the constraints can be
  satisfied together, and whether the template parses after
  substitution, not only the constraint spellings.

**Not supported** (rejected by the frontend): `long double` values
(including `long double _Complex`), `_BitInt` and decimal floating point. `setjmp`/`longjmp` and
signals compile as external calls outside the theorem; document this.

## The compiler

The architecture, the intermediate languages and the passes are designed
for this project, within these requirements:
- **Typed intermediate languages, restricted by construction.**
  - Registers and temporaries carry types, so well-typedness is
    structural and needs no inference-completeness proof.
  - Each language admits only what the next pass handles. An unsupported
    operation, addressing form or memory access width is unrepresentable,
    not proved absent.
  - Runtime helpers and builtins are referenced by construction, never
    looked up by name.
  - Invariants that are not structural (CFG dominance, liveness, symbol
    resolution, displacement bounds) are stated explicitly, and checked
    by proved checkers.
- **SSA middle end.** The middle end uses an SSA language. Its invariant
  is specified independently of its encoding:
  - edge arity and types;
  - definitions dominate their uses at the use site;
  - simultaneous transfer on incoming edges, including loop back edges.
  Prove SSA construction and destruction once. State every SSA pass's
  proof against the SSA semantics.
- **Register allocation, proved correct.** Use SSA-based allocation. For
  strict SSA with edge liveness and interchangeable registers, greedy
  colouring in reverse perfect-elimination order is optimal. Handle the
  constraints outside that result explicitly:
  - precoloured registers, and overlapping x86 register views;
  - register classes and tied operands;
  - spilling, coalescing, and scratch availability for spill reloads and
    parallel copies.

  Prove the allocator correct, terminating and total: it always produces
  legal code. A validator may remain as a debugging aid only.
- **Instruction selection from proved rewrite rules.** Write the rules in
  a small DSL, each one an IR pattern, the machine code it produces, and
  its side conditions, each with a proof against Kraken's semantics.
  - **Baseline:** every legal operation has a total baseline lowering, so
    selection never depends on a side condition holding.
  - **Termination:** prove that tiling terminates.
  - **Composition:** prove that rules compose correctly, accounting for
    live flags, clobbers, memory effects, traps and shared uses.
  - **Coverage:** a check at build time confirms that every IR operation
    at every type has a baseline rule, except signatures listed in an
    explicit, checked refused list (decision 41, 2026-12-16: currently
    floats, until their selection rules exist). The list must be empty at
    the end of the floats milestone.
- **Optimisations.** The repertoire is driven by profiling the benchmark
  suite against the performance target. Record each optimisation in
  `docs/OPTIMISATIONS.md`, with its expected benefit before implementation
  and its measured benefit afterwards. The candidate repertoire, so that
  the intermediate languages accommodate it from the start:
  - **Scalar optimisations:**
    - SSA construction and destruction;
    - sparse conditional constant propagation;
    - global value numbering or partial redundancy elimination;
    - dead code and dead store elimination;
    - copy propagation and strength reduction.
  - **Control flow:** jump threading, if-conversion to `cmov`, block
    layout, and tail calls.
  - **Loops:** loop-invariant code motion, induction-variable
    simplification, and unrolling.
  - **Inlining**, with a size model. A callee's definition is inlined only
    when it is known to bind at run time, since a visible ELF definition
    can be interposed.
  - **Memory:** provenance-based alias analysis, scalar replacement of
    aggregates, and promotion of stack slots to registers.
  - **Back end:** addressing-mode folding, coalescing and
    rematerialisation.
- **Verified optimisation.** Each optional pass either is proved, or is
  checked on each run by a proved validator. A pass returns either a
  proved improvement or an explicit "no change" decision, and the
  compiler then uses its input unchanged. A malformed certificate is a
  distinct internal error, proved unreachable. Totality therefore never
  depends on an optimiser heuristic.
- **Failure census.** `docs/COMPLETENESS.md` lists every error branch in
  the compiler. Each is either:
  - a documented rejection, decided by a source predicate that appears as
    a premise of the totality theorem; or
  - proved unreachable.
- **ABI compliance:** argument and return classification for every type,
  using the asm library's shared classifier. This includes structs and
  unions of every size and shape, varargs, hidden return pointers and the
  red zone. Aggregate lowering is inside the proof. Code compiled here
  must link and interoperate with GCC-compiled code in both directions.
- **Code models:** non-PIC, PIE, and `-fpic` shared libraries, each with
  the link model's lowering theorems.
- **Hardening options.** Each one states its guarantee:
  - `-fstack-protector-strong`: the canary check provably never fails
    spuriously on covered executions. A failed check is a stated trap
    behaviour, which can occur only after a stack-overwriting UB prefix.
  - `-fstack-clash-protection`: the probes provably never skip the guard
    page the stack premise assumes.
    - Dated exception (noted 2026-12-18; decision 62:b of 2026-12-17,
      #236): until milestone 11, `lean-cc` accepts the flag (`leanc`
      passes it, at v4.37.0 and v4.38.0-rc1 on x86-64 Linux) and emits
      no stack probes for it beyond those of its prologues, which grow a
      frame in probed steps of at most `guardSize`, 4096 bytes
      (docs/TRUST.md, *The finite stack*).
  - `-fcf-protection`: the CET targets and the ELF GNU property bits match
    the selected IBT or shadow-stack mode. A property note alone does not
    enforce CET.
  - `-D_FORTIFY_SOURCE`: through the object-size builtins above.
- **Debug information:**
  - `-g` emits line information. CFI is already emitted at every level,
    for every function within the backend's CFI limits (issue #247,
    docs/TRUST.md, *Call frame information*), so that `gdb` and
    `backtrace()` unwind through those frames (`backtrace()` in a link
    whose FDEs it can find, normally through the linker's `.eh_frame_hdr`,
    docs/TRUST.md).
  - In a later slice, DWARF variable locations: location lists for
    parameters and locals. A proved validator checks that each location
    entry describes a register or stack slot holding the variable's value
    under the simulation relation. It covers DWARF expressions, pieces, PC
    ranges and inline scopes. Claim only the subset the validator covers.
- **Reproducibility.** Output is byte-identical for identical inputs.
  Identical inputs means the same target, toolchain, sysroot, headers,
  date and time policy, paths and linker options. Support
  `-ffile-prefix-map` and `-fdebug-prefix-map`.
- **Compile time:** measured per pass, and for peak memory, from the first
  milestone. Validators must be fast enough for the compile-time target.

**Driver.** Provide `lean-cc`, usable as `CC=lean-cc` for ordinary Make,
Autoconf, CMake and Meson builds. It supports:
- `-c`, `-S`, `-E` and `-o`, and `-x <lang>`;
- `-I`, `-D`, `-U` and `-include`, and `-Wp,…`;
- `-M`, `-MM`, `-MD`, `-MMD`, `-MF`, `-MT` and `-MP`, with correct escaping
  in dependency files;
- `-L`, `-l`, `-shared`, `-static`, `-pie`/`-no-pie`, `-Wl,…` and
  `-Xlinker`, keeping the order of link arguments;
- `-fpic`/`-fPIC`, `-fpie`, `-fvisibility=`, `-ffunction-sections` and
  `-fdata-sections`;
- `-pthread` during preprocessing and linking, and `-m64`;
- `-g`, and `-O0`/`-O`/`-O1`/`-O2`, where `-O0` means no optional
  optimisations;
- `-std=` for the frontend's dialects, and `-w`;
- the flags `leanc --print-cflags` and Lake pass (`-fPIC`,
  `-fvisibility=hidden`, `-ffunction-sections`, `-fdata-sections`,
  `-ffp-contract=off`, `-fstack-clash-protection`, `-O3`, `-DNDEBUG`), so
  that `lean-cc` can be Lake's C compiler. `-O3` selects `-O2`'s
  optional rules, so the same code, but each level keeps its own unit
  record and proof identity (#424). The whole
  set is accepted today, and a Lake executable fixture compiles its C
  with it and passes `--check-image` (`docs/DRIVER.md`, *Lean's Lake*;
  `tests/run.sh`, area `lake`); milestone 14 adds the rest of the Lake
  integration (*Lean-toolchain interop* there);
- the hardening options above;
- `--version`, `-dumpversion`, `-dumpmachine`, `-print-file-name` and
  `-print-prog-name`, all answered honestly;
- response files (`@file`);
- C, assembly, object and archive inputs in link order.

Flags that don't affect semantics are accepted and ignored. Anything that
would change semantics is rejected. The layout requests
`-ffunction-sections` and `-fdata-sections` are accepted though, under
GCC, they can change observations that depend on placement (C17
6.5.9p6); `lean-cc` keeps its layout for them (docs/DRIVER.md). And
`-fstack-clash-protection` is accepted before milestone 11 under the
dated exception of *Hardening options* (decision 62:b).

## Testing

All of this runs in CI, apart from long runs, which are nightly. Fetch
third-party code at test time at the versions pinned in `tests/MANIFEST`,
with checksums, and never commit it.

1. **Differential testing.** Compare `lean-cc` output, the frontend
   interpreter and `gcc -O0` on:
   - the frontend corpus;
   - c-testsuite;
   - Csmith and YARPGen, with fixed seed ranges in CI and open-ended runs
     nightly.

   Require exact equality only where the interpreter establishes a unique
   observation. Elsewhere, require membership of the permitted set.
   Inconclusive interpreter statuses are reported, not counted as passes.
2. **ABI interop.** Generate random function signatures: scalars, floats,
   structs and unions of every size up to 64 bytes, packed aggregates, and
   varargs.
   - Include aggregates with both integer and SSE parts when one register
     bank is exhausted, and hidden return pointers combined with varargs.
   - Compile caller and callee by each of `lean-cc` and `gcc`, in all four
     combinations, and check every value. Include `va_arg` in both
     directions.
3. **Real programs.** Each must build with `CC=lean-cc` and pass its own
   tests. Record which objects `lean-cc` produced, which tests ran, and
   which exclusions apply.
   - SQLite: the amalgamation, the shell, `speedtest1` with a named query
     script, and its Tcl test suite;
   - Lua 5.4 and its official test suite;
   - zlib, with `make test`;
   - musl libc, with the test programs linked against the musl `lean-cc`
     built. Its `long double` code, assembly sources and nonlocal control
     transfer are excluded, and the exclusions are recorded;
   - Redis up to 7.2, or curl, as a large multithreaded application;
   - CPython and its test suite;
   - an Autoconf project, a CMake project and a Meson project, each named
     in the manifest;
   - the frontend plan's larger applications, once their slices are done.
4. **Generated-C bootstrap test.** `lean-cc` is a Lean program, and Lean
   emits C.
   - Pin Lean, and inventory the emitted modules, headers, native objects
     and FFI dependencies.
   - Compile the emitted C of `lean-cc` and of the Lean libraries it uses
     *with `lean-cc`*. Link it against the host-built Lean runtime.
   - Check that the resulting compiler's output is byte-identical to the
     normal build's on the whole test corpus.
   - Do the same for a Lean stage built from its emitted C, and run
     Lean's test suite on it.
   - Lean's runtime and native components stay in the execution chain.
     The test is evidence of robustness, not a verified bootstrap.
   - This test needs the header and compiler support that milestone 14
     lists for `lean.h` and Lean's emitted C (*Prerequisites* there:
     `noreturn` intake, declarations without a prototype, static
     flexible-array initialisers, function-pointer erasure, typed
     function-pointer arguments passed out to foreign code with their
     callback entry (the emitted `main`'s `&run_main`), atomics, TLS,
     `<math.h>`), which must
     land before
     it exits. Both stages (the `lean-cc` rebuild and the Lean stage)
     also need ordinary string literals, whose intake and lowering the
     compiler lacks (the intake refuses every retained literal,
     `docs/C-SEMANTICS.md`; the generated `Driver/CheckImage.c`, part of
     the `lean-cc` rebuild, calls
     `lean_cstr_to_nat("18446744073709551616")`; `lean-ffi-proofs`
     milestone 3's ByteArray map requests it earlier, through
     `lean_alloc_sarray`'s panic branch; it asks for a checked
     source-only admission of retained literals first, for its `clang`
     level, ahead of their lowering), and both stages also need
     floating-point
     pointers: the `lean-cc` rebuild recompiles the emitted C of
     `Init.Data.FloatArray.Basic`, which the compiler binary includes,
     and its `lean_float_array_uget` and `lean_float_array_uset`
     dereference `double *`, which the floats slice refuses
     (`docs/design/FLOATS.md`); the small EmitC fixture does not wait for
     them. The test does not wait for milestone 14's other parts
     (frozen-AST replay, Lake's shared-library checks).
   - The emitted C of pinned Lean programs is already a software-tracker
     target (`lean-binarytrees`, `lean-deriv` and `lean-rbmap` in
     `scripts/tracker/programs.toml`, generated by
     `scripts/tracker/packages/lean/emit.sh`, `docs/TRACKER.md`), so what
     blocks it is visible before this test can run.
5. **Debugging.**
   - `gdb` `bt` and `backtrace()` through compiled frames, under `-g`.
   - Variable locations under optimisation: at identifiable observation
     points (calls, volatile accesses, explicit breakpoints on marked
     statements), every variable reported as available must have the value
     it has at `-O0`.
   - Track availability separately, as a coverage goal: "everything
     optimised out" fails it.
6. **Linked-image check.** For every compiled program, check the linked
   executable or shared object against the program the theorem talks
   about. This covers instruction boundaries, data, symbols, resolved
   relocations and branch targets. Use the asm library's decoder and an
   independent disassembler.
   - The check is part of the delivery path. `lean-cc` fails if the
     linked image doesn't match.
   - Two mutually consistent bugs, one in the encoder and one in the
     decoder, can pass a round trip, so the independent comparison is
     required.
7. **Zero fallbacks, zero validator rejections and zero malformed
   certificates** across the whole test suite. Any occurrence is a
   failure.
8. **Reproducibility.** Build SQLite twice, in different directories and
   on different hosts, with debug information, `__FILE__`, date and time
   macros, and archives. Compare the outputs.
9. **Performance.** Pin the machine, CPU, GCC version, flags, inputs and
   repetitions before setting thresholds. Do this at milestone 1, and
   measure from then on.
   - **Benchmarks:**
     - CoreMark, following its run rules;
     - selected Embench-IoT workloads;
     - selected scalar, single-threaded Benchmarks Game C programs, each
       named and checked for output;
     - SQLite `speedtest1`;
     - named Lua workloads.
   - **Targets:** the geometric mean of runtime is at most **1.15×**
     `gcc -O1`, and no single benchmark exceeds 2×. Report per-workload
     ratios.
     - These thresholds were calibrated in December 2026. On a 29-workload
       suite on this platform, the parity reference measured a geometric
       mean of 1.14× `gcc -O1`. Its worst workload was 1.90×, and its
       range was 0.90–1.90×.
     - The benchmarks here differ from that suite, so recheck the ratio
       once the suite is pinned at milestone 1. If the reference ratio on
       this suite is materially different, record the new numbers.
   - **Code size:** report `.text`, read-only tables and total loadable
     size against `gcc -O1` and `-Os`, with a soft target of 1.25× `-O1`
     total loadable size.
   - **Compile time:** at most 3× `gcc -O1` on `sqlite3.c`, timing
     equivalent stages over repeated runs. Report peak memory and per-pass
     time.
10. **Semantics mutation testing.** Every injected semantics or lifting
    bug must be caught by some test (see *The source semantics*).
11. **Proof hygiene:**
    - the axiom check on both main theorems;
    - the independent-kernel check;
    - the check that the statements' set of dependencies is stable;
    - the audit of native primitives.

## Coordination between the four repositories

This project is four repositories, each built by its own agent running
`/goal PLAN.md`, all at the same time:
- `kim-em/lean-hardware-float`;
- `kim-em/lean-c-frontend`;
- `kim-em/lean-verified-asm`;
- `kim-em/lean-verified-c-compiler`.

This section is identical in all four plans.

**Ownership.**
- Each agent owns only its own repository. Never push to, open PRs
  against, or edit another one. Communicate through `STATUS.md` and
  issues, as described below.
- The `kim-em/kraken` fork belongs to the `lean-verified-asm` agent. If
  another repository needs a Kraken change, it asks for it as a request to
  `lean-verified-asm`.

**`STATUS.md`.** Each repository keeps `STATUS.md` at its root on `main`,
and updates it in every merged PR. It has these headings:
- `Toolchain`;
- `Milestones complete`, as a list of milestone numbers from its
  `PLAN.md`;
- `Available`: each capability other repositories may depend on, with the
  commit where it first appeared on `main` and a one-line description of
  its interface;
- `Waiting on`: each thing this repository is blocked on, naming the
  repository and the request issue;
- `Notes for consumers`: interface changes and planned breaking changes.

Read another repository's status with
`gh api repos/kim-em/<repo>/contents/STATUS.md -H "Accept: application/vnd.github.raw"`.

**Requests.**
- **Asking.** If you need something from another repository that isn't
  listed under its `Available` heading, open an issue there:
  - title `[from <your-repo>] <what you need>`, with the label
    `cross-repo`;
  - the exact interface you need;
  - which of your milestones it blocks.

  Check first that there isn't already one, and don't open duplicates.
- **Answering.** Read your own open `cross-repo` issues at the start of
  each working session and before opening each PR. Reply to each one
  with the milestone in which you'll provide it, or with a question.
  Prioritise requests that block someone else's current milestone.
- **Closing.** When the capability lands on `main`, close the issue with
  a comment giving the commit, and add the capability to `Available`.

**When something you need isn't ready.**
1. Work on something else in your plan that isn't blocked: a later
   milestone's independent parts, proofs, tests, documentation or
   performance. Record the blocker under `Waiting on`.
2. Don't build a stand-in for another repository's deliverable, unless
   your plan explicitly allows one. Two stand-ins are allowed:
   `lean-c-frontend`'s temporary floating-point module, and
   `lean-verified-c-compiler`'s milestone-1 hand-built AST and
   assembly-text printer.
3. Only if *everything* left in your plan is blocked, wait. Poll the
   dependency's `STATUS.md` and issues every 30 minutes, using your
   harness's facility for waiting on a condition, or a background
   `until …; do sleep 1800; done` loop. Never busy-wait. Resume as soon as
   the dependency is available.
4. If you have been completely blocked for more than 24 hours, say so at
   the top of `STATUS.md`, and keep polling.

**Consuming another repository.**
- Depend on it through Lake, pinned by commit in `lake-manifest.json`,
  never through a local path.
- Move the pin forward in a separate PR, only to commits that are on the
  producer's `main` with green CI.
- When a producer announces a breaking change under `Notes for
  consumers`, adapt to it in that same kind of separate PR.

**Kraken.**
- `lean-verified-asm` and `lean-verified-c-compiler` build against
  `kim-em/kraken` at the commit pinned in each repository's
  `lake-manifest.json`. If that pin doesn't exist yet or doesn't build,
  treat Kraken as a dependency that isn't ready, as above.
  (2026-12-18: corrected per ledger 81.)
- After that, Kraken is the `lean-verified-asm` agent's responsibility (see
  its *Working with Kraken*).

**Expected dependencies.** These are milestone numbers in each
repository's `PLAN.md`. They are approximate: the details go through
requests.

| Consumer milestone | Needs |
|---|---|
| `lean-hardware-float`, all | nothing |
| `lean-c-frontend` 1 | nothing |
| `lean-c-frontend` 4 | nothing: a stand-in for `lean-hardware-float` 6 and 7 (literals, C view) is used until they exist, and replaced when they land |
| `lean-verified-asm` 1 | the Kraken branch |
| `lean-verified-asm` 2 (integration gate) | `lean-verified-c-compiler` 1 |
| `lean-verified-asm` 3 (SSE instructions) | `lean-hardware-float` 3, and 7 for the C view |
| `lean-verified-c-compiler` 1 | nothing (it uses its allowed stand-ins) |
| `lean-verified-c-compiler` 2 | the Kraken branch |
| `lean-verified-c-compiler` 3 | `lean-c-frontend` 5 and 6, and `lean-verified-asm` 3–5 |
| `lean-verified-c-compiler` floats slice | `lean-hardware-float` 7 |
| `lean-verified-c-compiler` complex slice | the complex AST, layout and interpreter of `lean-c-frontend` 14, published on its `main`; the agreed complex entry in `docs/PROFILE.md`; the floats and varargs slices; `lean-verified-asm` 5 (the shared SysV classifier) and 8 (the proofs of its varargs prologue), unless the core proves those itself |
| `lean-verified-c-compiler` 6 (PIE, PIC) | `lean-verified-asm` 4 and 6 |
| `lean-verified-c-compiler` 9 (VLAs, TLS, atomics, inline asm) | `lean-c-frontend` 9, 10 and 13, and `lean-verified-asm` 10 and 11 |
| `lean-verified-c-compiler` 14, first exit (the C-level part) | nothing from another repository (it tests the mixed-role rejection with supplied occurrence lists); deriving occurrence roles from real preprocessing, and origin-aware pruning of mixed-role inputs, wait on `lean-c-frontend` 16's occurrence list and per-definition origins |
| `lean-verified-c-compiler` 14, slices that do not consume the frozen-AST API (memory-aware contracts, contract libraries, foreign storage announcements, and the source FOLLOWUP-7 step) | nothing from another repository |
| `lean-verified-c-compiler` 14, the image-check part (`toImage`, the frozen-AST compile API, the AST-only image check, the loaded-call fixture), split out as #293 (decision 79:b) | as `docs/design/IMAGE-CHECK.md` section 8 (#293) lists: the published freeze through the lvcc CFrontend repin (#294, merged), not kim-em/lean-c-frontend#200's outstanding deliverables |
| `lean-verified-c-compiler` 14, the exits that consume the frontend's frozen-AST or pinned-elaboration API (the emitted-C and parity exits; not #293's image-check part, nor the ordinary Lake PIE exit, whose source unit records replay unpinned, nor the inih exit, which needs only the visibility and ordinary intake and lowering rows above) | `lean-c-frontend` 16, which is only in part on its `main` (#225 has the pinned environment and the freeze), so the exits that use the outstanding kim-em/lean-c-frontend#200 deliverables (the occurrence list with origins, `elaboratePinned` with its source facts, the sidecar resolver and revalidation) need a later repin to the frontend commit that completes milestone 16, not the published freeze alone; for the emitted-C exit (and milestone 12's bootstrap), also the frontend's elaboration of GNU static flexible-array initialisers (kim-em/lean-c-frontend#214), landed and pinned |

`lean-verified-c-compiler` milestone 1 unblocks `lean-verified-asm`'s
integration gate, so it goes first. End-to-end tests of
`lean-c-frontend`'s features belong to `lean-verified-c-compiler`'s
milestones: no
`lean-c-frontend` milestone waits for another repository.
`lean-hardware-float` milestones 3, 6 and 7 unblock the most
work in other repositories, so they take priority within its plan.

## Milestones

Each milestone after the first is a vertical slice. It extends the source
semantics, the compiler and the theorems together. A slice's source
semantics may land first, in its own PR, while the intake still refuses
the feature, so the compiler, totality and the theorems are unaffected.
The compiler and proof PRs follow and open the intake last. The C
semantics of every feature in *Language scope*, including the
concurrency memory model of milestone 10, is a priority ahead of compiler
support. A slice passes a review gate
on its additions to `docs/C-SEMANTICS.md`, `docs/TARGET-SEMANTICS.md` and
`docs/SOURCES.md`. Each milestone has measurable exit criteria, together
with the test items above that apply to it: for example, a number of
Csmith seeds with zero disagreements.

1. **Skeleton and boundaries.**
   - CI, the driver, the licence manifest, `docs/SOURCES.md` and
     `docs/PROFILE.md`.
   - The common toolchain pin (see *Ground rules*) in `docs/TOOLCHAIN.md`.
   - The two-translation-unit fixture, shared with the companion plans
     (integers, globals and an external call), running end to end through
     an unverified placeholder backend, so the test harnesses exist from
     day one.
   - Run `lean-c-frontend`'s milestone 2 integration fixture (a
     two-translation-unit program with a hand-built AST) end to end.
   - **Do this first, and don't wait for the companions.**
     `lean-verified-asm`'s integration gate depends on this skeleton. Where the frontend can't
     yet parse the fixture, use a hand-built elaborated AST. Where the asm
     library isn't ready, the placeholder backend prints assembly text
     itself. Switch to each companion as soon as it can do the job.
   - The benchmark measurement protocol on the pinned machine, and
     per-pass compile-time tracking.
2. **The memory-bridge spike** (see *The memory bridge*). Fix the memory
   model, the uninitialised-read rule and the all-choices lifting of
   Kraken.
3. **First slice:** `int`, pointers, functions, `if`/`while`, globals and
   external calls. It includes:
   - the open semantics with callbacks and the external-contract format;
   - the lifting, a non-optimising compiler with total baseline
     selection, and the linked-image check;
   - both theorems end to end, including separate compilation with a
     foreign component;
   - the independent-kernel check and the dependency check on the
     statements.

   Remove the placeholder backend.
4. **Language slices**, one at a time:
   - all the integer types;
   - structs and unions, and their passing under the ABI;
   - bit-fields;
   - `switch`/`goto`;
   - floats;
   - varargs;
   - volatile;
   - the builtins, including the object-size builtins.
5. **Driver for real builds:** the driver flag set that real builds
   need, and the Autoconf, CMake and Meson projects. Each flag arrives
   with the slice that implements it: `-fPIC` with milestone 6, for
   example. The flags that Lake and `leanc` pass are all accepted
   today (*Driver*); milestone 14 adds the rest of the Lake integration
   and its exit tests. The pinned
   Meson project (inih) needs `-fvisibility=hidden` (`docs/TESTING.md`),
   which `lean-cc` honours since #469 (#245, part a), and `void *` values
   with object-pointer conversions to and from `void *`
   (`ini_parse_stream`'s `void *` parameters, `ini_reader_string`'s cast
   of `stream` to `ini_parse_string_ctx *`, `&ctx` passed to a `void *`
   parameter), which the intake accepts since #221, and automatic
   character arrays initialised from string literals (`section` and
   `prev_name` with `""`), accepted since #226. Its passing build is
   part of milestone 14's exit, and still needs function-pointer
   intake and indirect-call lowering (pinned inih
   r58 calls through its `reader` and `handler` parameters, which the
   intake refuses today; `ini_parse_file` passes `(ini_reader)fgets`,
   a function-pointer cast the intake also refuses, and
   `ini_parse_string` passes `(ini_reader)ini_reader_string`, a
   same-type cast that the frontend emits as `.cast`, not
   `.pointerToPointer`, and that `Slice.checkConv` refuses separately;
   both cast forms are part of this item, since `ini_parse_string` is
   compiled even when only file parsing is tested), and ordinary
   string-literal intake and lowering (`ini.c` keeps literals such as
   the mode in `fopen(filename, "r")`, which the intake refuses today),
   and uninitialised aggregate
   locals (`ini_parse_string` declares `ini_parse_string_ctx ctx;` and
   assigns both fields before use, which `Slice.checkCompInit` refuses),
   so the
   gate switches to success only when all four, with the function-pointer
   casts' lowering, have landed. Linking `(ini_reader)fgets` takes a
   shared-library function's address, which a PIE cannot link without
   the PIC slice's GOT (`docs/design/CODE-MODELS.md`), so until that
   slice lands the inih test executables are pinned to the non-PIE
   profile (`-no-pie`, through the canonical PLT entry); passing inih's file-based tests does not claim theorem
   coverage of the call through the cast, which the external-call
   compatibility rule leaves undefined until it is discharged. This milestone comes early, so that
   real builds exercise every later slice.
6. **Code-model slices:** PIE, then PIC shared libraries. The
   shared-object reader, the checked dynamic-load model and the modelled
   RELRO pages (`docs/design/CODE-MODELS.md`) are part of the PIC slice
   and prerequisites of its exit; the reader and the RELRO pages have
   landed (PIC PRs 2, 4a and 4b), and so has the library statement's
   start (PIC PR 5, #647: `Link.Profile.lib`); the part after the start
   (caller-owned stack buffers and the simulation, #645) and the
   checked `-shared` link (PIC PR 6b) remain.
7. **SSA and the proved allocator:** SSA construction and destruction, the
   proved SSA-based register allocator, and rule-based instruction
   selection with the coverage check.
8. **Optimisation slices**, one optimisation at a time, each with its
   proof or its proved validator, until the performance, code-size and
   compile-time targets are met.
9. **Further language slices:**
   - VLAs and `alloca`, with the stack-bound certificate;
   - TLS;
   - atomics under the sequential semantics;
   - inline assembly;
   - exit tests for these slices: `lean-c-frontend`'s test programs, with
     their expected observations, run end to end through `lean-cc`. These
     are its two-thread TLS and atomics programs (its milestone 9), its VLA
     programs (its milestone 10) and its inline-asm programs (its
     milestone 13);
     Note (2026-12-18): concurrency has its own compiler entry (decision
     44), so the TLS slice here delivers the TLS lowering and its
     sequential checks. The two-thread TLS programs move to milestone 10's
     exit tests, through that entry, which is the first verified admission
     of a `_Thread_local` unit. The atomics, VLA and inline-asm exit tests
     stay here.
   - complex numbers (`float _Complex`, `double _Complex`):
     - their lowering to two parts and their operations. Multiplication
       and division are lowered to proved, self-contained code, with no
       runtime helper calls, so no extra events appear in the trace;
     - the SysV calling convention, through the shared classifier:
       `float _Complex` is packed in one SSE register and `double
       _Complex` uses two, as arguments and as return values. An argument
       that does not fit in the remaining SSE registers goes entirely on
       the stack, and the registers stay available for later arguments;
     - exit tests for both precisions: differential tests with extreme
       finite operands, signed zeros, infinities and NaNs; ABI tests with
       GCC callers and callees in both directions, including complex
       arguments passed on the stack and read through `va_arg`. One case
       has exactly one SSE register left: seven named `double` arguments,
       then an unnamed `double _Complex` and an unnamed `double`. The
       complex value must come from the stack and the trailing `double`
       from the last SSE save slot;
     - `lean-c-frontend`'s complex call and return programs (its
       milestone 14), with their expected observations, run end to end
       through `lean-cc`.
10. **Concurrency:** the C11-fragment memory model, the x86-TSO lifting,
    and the concurrency theorem, including its preservation by every
    optimisation. It also gives a concurrent per-invocation source
    statement, the concurrent counterpart of `CallInTotal`, which tells
    an invocation's own outcome from another thread ending the process
    (a `[from lean-ffi-proofs]` request; its image transport stays with
    the concurrent per-call corollary, which is neither this milestone's
    exit nor #293's, which is sequential: it is a named compiler
    follow-up, the concurrent image corollary, with its own exit, a
    prerequisite of `verified_extern` milestone 8's threaded `lvcc`
    exit, so completing this milestone or milestone 14 does not
    unblock a threaded image guarantee). Its safety part is unconditional
    on progress; its totality part needs scheduling progress for the
    invocation's thread (another thread can otherwise run forever) as
    well as the environment's progress. Its environment interface exposes ordered foreign
    loads, stores and read-modify-writes (relaxed and acquire-release
    included) to source contracts, so a contract can state the
    acquire-release final drop of a separately built runtime (a `[from
    verified_extern]` and `[from lean-ffi-proofs]` request). Those
    contracts must also relate the ordered operation to the shared heap
    before and after the response, so the combination of these
    thread-aware operations with milestone 14's C-level memory views is a
    source-side prerequisite of the downstream concurrent proofs, which
    does not wait for `toImage`.
11. **Hardening and debug information:** the hardening options with their
    guarantees, DWARF variable locations with their validator, and
    reproducibility.
12. **Real code at scale:** musl, Redis or curl, CPython, SQLite's Tcl
    suite, and the generated-C bootstrap test. This includes building musl
    through `lean-cc` and running libc-test, and running the other
    projects' test suites through `lean-cc`.

End-to-end tests of `lean-c-frontend`'s features belong to these
milestones, not to `lean-c-frontend`'s. When one fails because of the
frontend, report it to `lean-c-frontend` as an issue.
13. **AArch64**, as a separately scoped target. It is built on:
    - Kraken's AArch64 semantics;
    - the companions' AArch64 instances;
    - AAPCS64 aggregate and varargs rules (complex values pass as
      homogeneous floating-point aggregates), relocations, FP/SIMD
      register preservation, and an Arm floating-point environment.

    The intermediate languages stay target-neutral above instruction
    selection, with the target as an explicit parameter from milestone 3,
    so this milestone adds a back end, not a redesign.
14. **C function specifications and Lean-toolchain interop.** Not ordered
    after 13: its slices start as their prerequisites land. Everything here
    is generic C; the downstream repositories (*Components*) supply what
    is specific to Lean's runtime. Where this milestone cites a landed
    definition by name (in `VerifiedCCSpec/C/CallSpec.lean`,
    `VerifiedCCSpec/C/Step.lean`, `VerifiedCC/Target/ImageCheck.lean`,
    `VerifiedCCSpec/Target/X64/Link.lean` and the intake's
    `VerifiedCCSpec/Frontend/Slice.lean`), the definition is
    authoritative: the plan states only what a slice adds or changes,
    not how the landed code classifies each case.
    - **First exit: the C-level part** (#239's `C.CallInTotal` and
      `C.CImplements`, #241's `VerifiedCCLogic` and `c_exec`; requested
      in #261; `C.CallInTotal`, `C.CImplementsFrom`, `C.CImplements` and
      `StartupEstablishes` have landed in `VerifiedCCSpec/C/CallSpec.lean`,
      #495, #496 and #519, and #241's part has not). These are statements
      and proof tools about C units in
      the C semantics, and nothing in them mentions an image, so this
      exit depends on none of the image work: not `toImage`, the
      AST-only image check, the checked link profile, PIE and PIC
      (milestone 6), foreign TLS or the image startup obligation
      (startup safety for every matching `ImageStart`). It is a release
      gate of its own, not an ordering constraint: some of that work
      has landed independently already (PIE, the foreign `PT_TLS`
      reader, #296, the frozen-AST compile API, #483, and the AST-only
      image check with the first part of its handoff, #648, #662, #680),
      and the rest may
      land before or after it. What depends on part of this exit is
      #293's theorem chain: `ImageGuarantee`, the call-local refinement
      theorem, `CImplements.toImage` and the loaded-call fixture
      (`docs/design/IMAGE-CHECK.md` PRs 2 to 4 and 7b) consume #239's
      statements, which have landed, not #241's `c_exec` or admission
      tool (the fixture can discharge admission by proof); #293's
      compile and replay chain (PRs 5, 6 and 7a) needs neither
      (`docs/design/IMAGE-CHECK.md`, sections 8 and 9).
      Consumers still prove the source `C.StartupOK`
      for their units (below). `lean-ffi-proofs` milestone 1 and
      `verified_extern`'s `clang` level (its milestone 1) need only this
      exit; the C-level slices after it (memory-aware contracts, contract
      libraries, foreign storage announcements, and a checked
      source-only admission of retained string literals, for
      `lean-ffi-proofs` milestone 3's ByteArray map, before literal
      lowering) are prerequisites of
      later `clang`-level bindings (borrowed objects and on) and do not
      wait for `toImage`; `verified_extern`'s object-built `lvcc` level
      (its milestone 1b) uses the existing `lvcc-compile` interface on
      clang's preprocessed snapshot with an AST record checked by
      `--check-ast-record` (#290, #298), not this milestone's work, and
      the compile-AST API, the linked-image check and per-call transport
      are its image-checked `lvcc` level (its milestone 8), and so is #239's `ImageGuarantee` (designed in
      #293, `docs/design/IMAGE-CHECK.md`, section 9: the trusted statement
      is its PR 2, ahead of the call-local refinement theorem, PR 3, which
      is proved against it, and `toImage`, PR 4). Memory-aware contracts and contract libraries
      are not prerequisites of the first exit: scalar specifications use
      today's contracts and already read the memory around the call
      (`Mem.envView`, as the landed `flag_observed` fixture does), and
      the specifications that need memory-dependent response permissions
      or #237's shared view follow when the memory-aware slice lands. The scalar
      admission condition (`CallAdmits`, `VerifiedCCSpec/C/CallSpec.lean`)
      asks that, at every covered target, for every outcome of the
      `callIn`'s operations and every successful decoding of its
      arguments there, `BindParams` binds the whole parameter list
      jointly in the resulting full memory (otherwise `callInUB` fires
      before the body); target eligibility (`SymAddr`), decoding (which
      may fail, leaving the condition vacuous without admitting a call)
      and the contract's admission (`ContractOK`) are separate checks.
      Binding depends on the full post-decoding source memory, private
      blocks included, which a top-level contract's shared view does
      not show, so this exit also supplies a checked admission check
      for that condition over the full state (#241), which
      consumers' coverage proofs use (a `[from lean-ffi-proofs]`
      request); that admission restriction is
      part of the scalar proofs' premise,
      separate from backend acceptance. From the first source-only intake
      change (the earliest is `lean-ffi-proofs` milestone 2's smoke-test
      admission of `lean_thunk_get`'s atomic member and pointer cast,
      before their lowering, below), not from the later literal slice,
      two predicates are distinct, and their split is a prerequisite of
      that first change: source admission (the checked
      intake result `FrozenUnits` and the `clang` certificate state,
      which admits a source-only construct such as a retained literal) and backend acceptance (the slice
      check that the frozen compile path and the totality theorem's
      compilation premise use, which refuses it until lowering lands),
      so a `clang`-eligible unit is not thereby an accepted `lvcc` input.
      The scalar premise is likewise separate from the machine-stack
      headroom premise. The first exit
      includes the invariant-relative forms its consumers need, since
      arguments and shared entry memory cannot express a precondition on
      a private `static` (a divisor an earlier call initialises):
      `C.CImplementsFrom units E Inv sym spec`, which proves the call at
      every admitted entry: a waiting configuration whose top frame is
      no internal one (`CallerStack`) and whose memory is well formed
      (`MInv`, which every state reachable from startup has in a program
      whose units meet `UnitsAt`, `SInvAt.star`), for which `sym` has
      exactly one definition in the units and the address names it as
      its one eligible target in every outcome of the operations
      (`SymAddr`; the one-definition part holds even when the operations
      have no outcome), whose response the contract permits
      (`ContractOK`), that meets `spec.pre` and `CallAdmits`, and every
      outcome of whose operations satisfies a memory invariant `Inv`
      (which may describe private blocks and shared ones), callbacks
      included, and re-establishes `Inv` (`KeepsInv`) at the invocation's
      own return and at every event inside it that passes control to the
      environment with a callback admissible (`Yields`: each external
      call, and each assembly block with `asmMemory`, nested callbacks'
      included, whether or not the contract lets the environment call
      back there); `C.CImplements` is the form with
      the baseline invariant `Mem.EnvClosed`, which the semantics
      establishes at startup and keeps at every reachable waiting state
      where a callback is admissible (not at every waiting state: a
      `(uintptr_t)&s` can expose a private `s` before an operand-only
      `asm` waits), and for which the semantics also supplies `KeepsInv`
      (#496, `VerifiedCC/Proof/CallSpec/EnvClosed.lean`). A callback can enter
      before the outer call returns, while the outer call has `Inv`
      temporarily broken (a private `static` cleared, then restored), so
      re-establishing `Inv` at each yield is what lets a nested entry
      start from it; but the environment's operations after the yield
      may break it again (a foreign write of a shared divisor), so a
      callback's `CImplementsFrom` assumes `Inv` of every outcome of its
      entry operations, before decoding and binding, and keeping `Inv`
      across its own steps is the environment's separate obligation
      (the image side's invariant-relative handoff,
      `docs/design/IMAGE-CHECK.md`). Also part of it is
      `StartupEstablishes units Inv`, that every startup memory whose
      static initialisers are defined (`C.StartupOK`) satisfies `Inv`.
      Both are C-level statements. The image starts from the pinned
      memory instead (`ImageStart`'s `pin T units L m`, carrying the
      link's placement constraints), which `InitMem`, with no
      constraints, excludes, so the image handoff must establish `Inv`
      on each pinned start whose pinned memory meets `StartupOK`,
      directly or by a proved transport lemma, which must carry both
      `Inv` and `StartupOK` across the pins (`StartupOK` of the pinned
      memory does not give it of the unpinned one: an alignment check in
      a static initialiser's cast, C17 6.3.2.3p7, can pass only once the
      address is fixed); `docs/design/IMAGE-CHECK.md`, #293, owns it. The trace-aware form (`CallSpec`'s
      `ends` for a process end and `trap` for a trap, separate
      predicates on the invocation's trace, and `post`, which receives
      the trace through the matching `retOut`, all carried by
      `CallInTotal`) is part of it too, and so is the trace on successful return: the
      call's allocator events, allocation-complete, on a normal return as
      well as for `ends`, which a `reuses` proof needs (`lean-ffi-proofs`' and
      `verified_extern`'s requests). Complete means
      every allocator action on a block shared with the units (an
      `EnvOp.alloc` or free the semantics records) and every call the
      units make to an allocator function, which `toImage` preserves;
      automatic objects, which the semantics allocates on block entry and
      the compiler may eliminate, are not allocator actions and are not
      observed; an allocation a foreign call makes without sharing it
      (a transient temporary, or a block kept in a private cache) is not
      counted, nor is a call to an allocator defined in a linked unit
      (calls between linked units are not trace events, and inlining can
      remove them), so `reuses` draws evidence from absence in the trace
      only for the actions the trace is complete for, and the unobserved
      cases need the separate evidence below; a binding that claims `reuses` (no
      allocation) also needs evidence that no such otherwise unobserved
      allocation happens. A contract cannot supply it: a foreign helper
      that allocates and frees a private temporary and one that
      allocates nothing make the same trace, so a predicate over the
      trace cannot tell them apart (and `EnvOp.alloc` creates an
      exposed, shared block, not a report, so the trace cannot report a
      private allocation without exposing it). The evidence is
      therefore an obligation about the actual resolved foreign
      implementations the call reaches, at both guarantee levels,
      outside the source semantics, on which the source proof and its
      `toImage` transport rely; it also needs
      the allocators it relies on to be outside the linked units (or
      separate evidence for them), premises of that claim and not of the
      scalar first exit. Also part of it is
      occurrence-aware slice intake: `Slice.intake` taking the
      occurrence-keyed `systemFiles` (*Compiling a frozen AST*), since the
      current slice classifies by file path and a header included as both
      a system and a user header cannot be classified by it, and the
      consumers' `FrozenUnits` need it before the compile-AST API (a
      `[from verified_extern]` request). The intake API ships with the
      first exit; exercising it on headers with both user and system
      occurrences needs the frontend's per-definition origins (frontend
      milestone 16), so that case is not part of the first exit's
      criterion, and the dependency table says so. Until those origins
      are available, intake rejects a unit with a header that has both
      user and system occurrences, rather than pruning by path (which
      could drop a user definition as though it were a system one), and
      a test checks that rejection. Nor does a passing role check make
      path-based pruning safe: `#line` can give a user definition a
      system header's presumed file name, so until per-definition origins
      exist, the first-exit API keeps every definition whose origin it
      cannot establish from the occurrence list (agreement of a
      definition's presumed file with a genuine system occurrence is not
      origin evidence, since `#line` after including that header can give
      a user definition its name), so it prunes no definition whose
      system origin is not established independently of its path, or
      refuses the unit; it never drops one by `loc.file` alone. The rule applies to occurrence-bearing
      inputs (a frozen unit, or the pinned-environment driver mode;
      frozen units on the published freeze, before the origins, use
      #293's interim classification instead, a scoped exception it owns,
      `docs/design/IMAGE-CHECK.md` section 5):
      ordinary unpinned `lean-cc -c` has only the
      marker-derived system-file set, so it keeps today's path-based
      pruning, outside the occurrence-aware guarantees and outside the
      frozen-versus-source comparison. A set of system occurrences cannot
      show that a header also had a user occurrence (one that leaves no
      AST node), so the intake API takes every occurrence with its role
      and canonical file identity (two logical paths can alias one
      physical header; a test covers the alias case);
      the first exit's tests supply that list directly, and obtaining it
      from preprocessed source needs the frontend's occurrence list with
      roles (a `[from lean-verified-c-compiler]` request on
      kim-em/lean-c-frontend#200, frontend milestone 16), which the
      consumers need anyway. The first-exit forms take no separate
      source configuration: the per-unit profile is part of `Linked`,
      and `srcOf` takes none (`VerifiedCCSpec/C/CallSpec.lean`).
      Visibility is not an input of `srcOf` or of source startup's
      shared symbols: in the executables supported today (non-PIE and
      PIE; `-shared` is refused) it changes no source behaviour, since
      nothing can be interposed and `ExportReach` already lets the
      environment reach a hidden definition by name, which
      over-approximates. #469 admits default and hidden visibility
      attributes in `C.Linked.WF` (with `visDef`) and adds
      `Compile.Opts.hiddenDefault`, which `srcOf` ignores. Making each
      unit's effective default visibility and its attribute overrides
      inputs of `srcOf` and source startup is part of the `-shared`
      slice, where interposition first matters (*Lean-toolchain
      interop*).
      Startup needs nothing new here: the source `C.StartupOK` statement
      is already in `VerifiedCCSpec`, and consumers at the `clang` level
      prove it for their units. Exit: `C.CallInTotal`,
      `C.CImplements` and these forms in `VerifiedCCSpec` (landed);
      `c_exec` proving a scalar loop with a non-vacuity theorem; and the
      checked admission tool (#241) for `CallAdmits`, proved sound: a
      general decision procedure is impossible, since the environment's
      `imageArea` is an arbitrary predicate that `CallAdmits` can depend
      on, so the tool works over a checked finite representation with
      decidable queries, or produces a proof and may answer
      inconclusive;
      the tool is exercised on an actual call attempt into a fixture with a
      parameter (one attempt it admits and one whose binding fails); the
      occurrence-aware intake API above, with its tests on supplied
      occurrence lists (the mixed-role rejection, the alias case and
      the refusal to prune a definition of unknown origin); all
      with the standard axioms only and the independent-kernel check.

      Undefined behaviour is a proof obligation of this part, not
      something the semantics leaves stuck. In the C semantics it is an
      explicit outcome: a step to the state `wrong`
      (`VerifiedCCSpec/C/Step.lean`, `State.wrong`), which the LTS reports
      as `ub` and a behaviour as `Beh.ub` (`VerifiedCCSpec/Sem/Behaviour.lean`),
      distinct from a stuck state (`LTS.Stuck` excludes `ub`). The
      refinement theorem applies to unsafe sources too: `Beh.ImprovesBy`
      permits any target behaviour that extends a trace prefix (matched
      through the ABI relation, `HasPrefixBy`) at which
      the source reaches `Beh.ub`, so deviations justified by the source
      start only after undefined behaviour, and after it any continuation
      is permitted (`SafeAt` also admits continuations after an
      environment contract violation and witnessed stack-exhaustion
      faults after a matching prefix, which are not source UB).
      The safe-program corollary is the one that needs a no-UB proof:
      `SafeAt` takes `Sem.Safe`, that no source execution reaches `ub`, as
      a premise (`VerifiedCCSpec/Correctness.lean`), and so does `toImage`. So `C.CallInTotal`, and with it
      `C.CImplements`, states that no execution of an admitted call
      reaches undefined behaviour, which the user's proof establishes,
      with one exception: a response the contract permits whose
      operations need a placement and have none (`EnvPlaceStep`,
      `Step.envPlaceUB`) is assigned to the environment and excused by
      `CallInTotal.safe`, though `Sem.Safe` counts it; the units' own
      placement failures (`Step.retOutShareUB`, `Step.asmS0PlaceUB`)
      stay covered. So `toImage` takes a separate premise that no
      reachable source response takes that fallback
      (`docs/design/IMAGE-CHECK.md`, section 4).
      A consumer that compiles the unit with another compiler, such as
      `verified_extern`'s `clang` level, relies on exactly that, since
      such compilers optimise on the absence of undefined behaviour.
      That reliance holds only where the semantics is no more defined
      than the other compiler: a `CallInTotal` proof does not establish
      the absence of undefined behaviour under clang's semantics where
      this semantics defines more than ISO C (`docs/C-SEMANTICS.md`
      lists each place). Some are matched by flags (the profile without
      strict aliasing, `-fno-strict-aliasing`); others have no flag (this
      semantics ignores `restrict`, whose promise clang exploits), so
      such a consumer rejects units that use them or discharges the
      extra obligation separately. `docs/C-SEMANTICS.md` keeps that list
      complete, as a deliverable of the first exit. Such a consumer must
      also compile the unit the proof is about, not the source again:
      another preprocessor can select a different branch from identical
      source (`lean.h` chooses its floating-point code by
      `__has_builtin`), so it compiles a printing of the post-intake
      unit, as `verified_extern`'s `clang` level does, naming that printer
      and its correctness in its trusted base, or checks that the printed
      and proved units correspond. Undefined behaviour
      is not the only difference: such a consumer's compiler must also
      make the modelled implementation choices
      (`lean-verified-c-compiler`'s `docs/PROFILE.md`), for instance
      separate rounding of `a*b+c` where clang would contract it to an
      FMA (`-ffp-contract=off`), since a contracted result can take a
      branch whose safety the proof never established; the consumer pins
      a profile of flags matching every modelled choice, or rejects or
      discharges each difference explicitly.
      Calls are not the only difference either: clang folds or
      substitutes calls to library functions it knows (`strlen("abc")`
      to `3` at `-O2`), while the C model records an external call
      governed by its contract, so a trace proof could describe a call
      the delivered code never makes; the consumer disables builtin
      substitution for every contract-governed function (`-fno-builtin`,
      or `-fno-builtin-NAME` for each), or shows that each substitution preserves every guarantee it exports (the result, memory effects and safety, not only the trace).
      Nor does `-fno-builtin` stop clang from introducing calls of its own (`memset` for a large zero-initialised local aggregate whose address escapes, where the C model has stores, not an external call), so the consumer trusts the resolved helpers to perform exactly the stores the model has, whichever trace option it takes, and either excludes such compiler-introduced helper calls from the trace it exports or restricts the trace guarantees it exports.
    - **Memory-aware contracts.** `Contract.allowed` and
      `EnvSpec.topLevel` also receive memory, through a new projection
      onto the live shared blocks with revealed addresses (the view is
      keyed by address, so a shared block with no address, which an
      arbitrary `MInv` entry memory can hold, has no entry; #239's
      migration of `CallEntry` and `CallSpec` uses the same domain). The slice is split by owner: #237
      gives `Contract.pre`, `Contract.allowed` and `EnvSpec.topLevel` the
      shared view, with the arguments' presentation, through C, `Lc` and
      `Cfg`; #699 holds what #237 defers (the second view below,
      allocator identity, the typed `va_list` cursor projection,
      AbiMatch's target-side preservation of the view, the projected
      history and the `AsmContract.allowed` extension); moving
      `CallSpec` and `CallEntry` to the shared view is #239's; contract
      libraries are #238's. The view is keyed by address, not by
      source block identifiers, so it is invariant under renaming
      blocks: a contract cannot tell whether an earlier private
      allocation was removed, which keeps the compiler's freedom to
      remove allocations, provided the removal preserves the projection
      itself, definedness and byte values included (a shared byte holding
      one fragment of a revealed pointer to a live private object has a
      concrete value, `intByte`, that becomes masked if the pointee is
      erased; C17 6.2.6.1p4, 6.5p7 let a character copy put it there). Pointer arguments (`List Val`) also carry block
      identifiers, as do pointer fragments in the bytes of a by-value
      `struct` or `union` argument (`Val.agg`), so they are normalised
      the same way, fragments included, after the argument's padding
      rule (`PadStore`, as `ToAbi.agg` applies it: a fragment copied into
      padding is not presented, so `pre` cannot tell it from integer
      padding), in the ordinary entry and UB rules and in `ExtPreOK`
      alike, with a test of the value `pre` receives (an aggregate of
      unknown layout, which has no `PadStore` derivation, is the domain
      guards' case, below); but without
      losing provenance: a pointer is presented as its address together
      with the base address, extent and writability, all block-level
      facts: a C17 precondition about a designated subobject (`memset`
      over a `const` member, C17 6.7.3p6; `strlen` of a member array,
      whose scan may not pass its end, 6.5.6p8, 7.24.6.3p2; a union's
      const and writable members share an address, extent and block
      permission) needs a separate witness about the designated range,
      and until that evidence exists such a contract is restricted to
      whole-block preconditions (the block's permission tells a writable
      buffer from a read-only object with the same bytes, not a member
      from its enclosing block), allocation kind
      and allocator identity (origin evidence that `EnvOp.alloc`, which
      today carries only address and size and also announces writable
      static storage, does not supply: an origin on the announcing
      operation, preserved through boundary matching, is a prerequisite of
      the allocator-aware contracts; so `free`'s precondition and downstream
      `AllocView` can tell a `malloc` block from a writable static object
      of the same layout, without block identifiers) of each live
      shared block its provenance may designate (the view does not record
      whether two unresolved pointers share one provenance choice, so no
      contract can depend on that correlation, a documented restriction
      on what contracts can state): none, one, or, for an unresolved pointer
      reconstructed at the boundary between two adjacent objects, both
      candidates, which the boundary shares without choosing
      (`docs/design/MEMORY-SPIKE.md`) until the semantics resolves it.
      That form is invariant under renaming and
      still tells a one-past pointer from the base of an adjacent
      allocation at the same address, and an unresolved pointer from one
      already committed to a block, so `pre` keeps provenance-sensitive
      obligations such as passing `free` a pointer an allocator returned
      (`docs/C-SEMANTICS.md`, *External contracts*). `pre` is a source-side check
      only. The ABI-facing response checks (`allowed`, `topLevel`) use
      raw addresses, which is what AbiMatch relates to the target.
      Indeterminate bytes are masked in the view, by the source's byte
      definedness, not by layout: padding is masked only where the
      semantics leaves it indeterminate, since a static initialiser's
      flattened bytes in the frozen AST define it (zero where the pinned
      frontend applies implicit initialisation, C17 6.7.9p10; the view
      keeps whatever defined bytes the AST supplies) and an aggregate
      store can give it a readable value
      (`docs/C-SEMANTICS.md`). The target has no definedness, and a
      concrete zero there could stand for either, so AbiMatch carries the
      source's mask as ghost data in its boundary snapshots, and the
      target view is the target's bytes under that carried mask. A masked
      byte matches any target byte. A lone pointer fragment in a shared
      buffer whose pointee is neither shared nor revealed
      (`docs/design/MEMORY-SPIKE.md`) is not indeterminate, but its
      concrete value depends on a placement the source may not have
      chosen. Snapshot capture is not a read: it neither exposes the
      pointee nor widens what the environment may access. The view
      presents such a fragment abstractly (masked to contracts, like an
      indeterminate byte), and AbiMatch relates it to the target bytes
      under the placement once that is fixed. An
      exposed `va_list` is not a byte region in the view: its
      representation is opaque (decision 50:b, `va_list` as an abstract
      cursor). The abstraction hides the `va_list` object and, on the
      target, its backing storage, the register-save and overflow areas
      that `ExposeClosure` shares today (`docs/C-SEMANTICS.md`); the
      cursor design removes them from the source. A foreign traversal
      (`vprintf` reading and advancing the cursor) is not a source event:
      AbiMatch's `VaListAt` case matches the remaining arguments with the
      machine representation at the call, the cursor is spent on return
      (decision 50:b, *outbound calls consume*), and nothing the callee
      does to the backing storage is visible to the source. Removing the
      backing blocks also removes the path by which `ExposeClosure`
      reaches pointers stored in them, so the cursor's pointer-valued
      remaining arguments are sharing roots of the call (a local string
      passed only as a `%s` argument is shared, and `vprintf` can read
      it), and so are whole pointers inside aggregate remaining
      arguments (a struct carrying a buffer pointer), as the old rule
      followed whole pointers in shared storage, without exposing the
      cursor or its storage. So the view
      presents the list through a typed cursor projection,
      the remaining arguments of the cursor its token names, normalised
      with provenance as ordinary pointer arguments are (a `%s` pointer
      one past one object must not pass for the string starting the next),
      which is what `vprintf`'s contract needs; the raw ABI projection
      (the `AbiVal.vaList` value of a call that passes it) is kept for
      matching. AbiMatch's `VaListAt` case matches that
      projection against the machine's `va_list` representation; that
      case is staged in AbiMatch's PR F (`docs/design/ABI-MATCH.md`), a
      prerequisite of the cursor projection, so the scalar AbiMatch work
      landing does not unblock it. PR F's exit still refuses `va_start`
      and its classifier covers scalars only, so the compiled path where a
      unit creates a cursor and passes an aggregate remaining argument
      also needs accepted `va_start` lowering and aggregate varargs
      matching; a scalar-only exit comes first, and since a compiled
      unit has no other way to create its first cursor (inbound lists are
      out of scope), that exit's compiled fixtures need accepted scalar
      `va_start` lowering, scheduled before it; without it the scalar
      exit is semantics-only. The
      projection covers lists the units create or pass on. Inbound lists
      stay out of scope, as AbiMatch's design restricts them
      (`docs/design/ABI-MATCH.md`, Q4 a): a call in with a `va_list`
      parameter is `callInUncovered`, and `va_arg`, `va_copy` or
      `va_end` on a list with no cursor record, in storage outside the
      compiled units (foreign code started it, reached by an indirect
      handoff), is an observable `envBad` step, as AbiMatch's design
      states both conditions; a missing record in unit-owned storage is
      program UB, and a recorded cursor in foreign storage is covered. Lifting that is a later
      AbiMatch case, not part of this milestone. The type
      information is not in the bytes, so AbiMatch takes it from the
      related source state (its relation witness), not from the target
      event, which stays a machine fact (`docs/design/ABI-MATCH.md`). AbiMatch proves that it preserves the whole
      normalised view and arguments, the cursor projections included, so
      a contract's verdict is the same at the source and at the
      target. `Mem.envView` erases only `extDefs` and still shows private
      blocks, so it is not that projection, and `Contract.pre` moves to
      the new projection too: no external-call or top-level contract sees
      private memory. Inline assembly's `AsmContract.pre` is unchanged,
      and #237 keeps `AsmContract.allowed` as it is too, but
      `AsmContract.allowed` must later receive the shared view (#699): it
      sees the global trace, the block's inputs and its own history
      only today. The history records the block's earlier `asmStep`
      operations, so some facts about bytes they wrote are expressible
      already, but a precondition on the current shared state (a byte an
      ordinary C store set before the block, which no input or history
      shows) is not, and for a callback from a pending `asmMemory` block
      (whose own `callIn` may carry only input and output operations,
      `asmRespOK`) `toImage`'s callback coverage needs it
      (*Prerequisites*); its fixture requires both a byte an earlier
      `asmStep` changed and a byte set by a C store before the block. The trace
      is a second route to memory: contracts and `CallSpec`'s
      predicates receive it, and since #493 each `retOut` event carries
      a `Snapshot` that AbiMatch relates to the target's whole data
      memory, so an earlier return's snapshot could show a byte that is
      private now. A `Snapshot` is only bytes, and current memory cannot
      say afterwards which of them were shared at that return (the
      object may have died since), so each `retOut` also carries, as
      data, the mask of bytes shared at that return, and contracts and
      specifications receive the history with each snapshot restricted
      to its mask; `CImplementsFrom`, which quantifies over a supplied
      `log`, takes the masks from it. The full snapshot stays for the
      boundary relation. Until that lands (#699), a contract that reads
      a past snapshot can see private bytes, a documented exception to
      "no contract sees private memory".
      Today `pre` is checked before `ToAbi` and `ExposeClosure` share an
      external call's argument blocks. With the shared-only view, `pre`
      and `allowed` see memory after that exposure, in both the
      successful-call rule and the UB rule, so that a local buffer
      passed to `strlen` is visible to its contract on the first call.
      Exposure chooses placements, and `pre` can now reject some and
      accept others (a contract requiring a 16-byte-aligned address for
      a local with 4-byte alignment), so contract UB is checked for each
      chosen placement, keeping the non-angelic placement rule
      (`docs/C-SEMANTICS.md`), not only by the absence of a call step.
      The domain guards that keep a call outside the ABI domain from
      being classified as UB (`FltCallOut`, a `long double` argument;
      `CallReady`, an aggregate of unknown layout) cannot wait for a
      successful `ToAbiList`, so #237 gives them `ExtPreOK` (#237's
      ruling: `pre` at every `ExposeClosure` outcome from the call's
      memory, vacuous when there is none), whose exact form #237 fixes.
      The requirement on it is that a guard never classifies as UB a
      call that ordinary argument conversion would make defined: where
      the arguments the ABI can represent would reveal or expose blocks
      (`PtrToInt`, `ToAbi.agg`'s `ExposeFrags`, after `PadStore`), the
      guard does the same before judging `pre`, and where missing layout
      information leaves `pre` undecided, the call stays outside the
      domain; only a definite failure of `pre` is UB. A call such as
      `f(1.0L, buf)` with a precondition on `buf` is outside the domain,
      not UB. The fixtures pass a pointer to a local buffer in a real
      aggregate member to both guards, a fragment only in padding as a
      negative case, an already-shared, unrevealed pointee, and an
      aggregate of unknown layout whose precondition depends on a
      defined member (`struct S { enum E e; unsigned char tag; }`, with
      `tag == 7` required), beside one that is false whatever the bytes. The check of a proposed
      `extRet`, `envStep`, `exit` or `abort` (`allowed`, `topLevel`) sees
      the memory of the waiting state immediately before that response,
      so it includes environment steps that wrote or freed memory after
      control passed to the environment (a decrement contract judging a
      free on `extRet` sees the count after the decrement). The check of
      a `callIn` (`ContractOK`, through `topLevel` with nothing pending
      or the innermost pending external call's `allowed`) sees the memory after the
      event's operations, in every outcome of them, where its arguments
      are decoded. With an `asm` block innermost, `ContractOK` keeps
      `AsmContract.allowed` and `asmRespOK` unchanged, seeing no memory,
      for every response until #699's extension. So there are three sampling points: the memory after
      a `callIn`'s operations (its check), the memory immediately before
      a response (the other responses' check), and the shared view at
      the last transfer of control to the environment (the second view
      below). The second view does not stand in for the memory
      immediately before a callback's operations (an `envStep` may set
      a flag that the callback's own operations clear again); a policy
      about that state needs that view too, or a proof that the fact
      is recoverable from the history. The placement fallback
      (`envPlaceUB`) keeps its check on the memory before the operations,
      which have no outcome there. This is #237's interface. A
      contract also sees the shared view when control passed to the
      environment, kept for each pending call and, with nothing pending,
      the view at the last transfer of control to the environment at the
      top level (startup or the last `retOut`), kept across the top-level
      `envStep`s FOLLOWUP-7 adds, since a later `envStep`
      can overwrite a byte the response depends on (the entry-memory
      promise of *Environment contracts*), so it receives both views;
      this second view, kept in every IR's pending frame, is deferred
      from #237 to #699. These are source-side, state-level checks: the
      pre-response view is the source state before the response step,
      and masks and type information stay there; a `callIn`'s check sees
      the source state after the event's memory operations, which
      AbiMatch relates to the machine memory after those operations.
      `CallAdmits` stays a separate condition, on binding in the full
      decoded state. On the target side AbiMatch's matching
      relation supplies the corresponding machine memory before each
      response, `extRet` included (whose event carries memory after its
      operations), so target events stay machine facts. A `docs/C-SEMANTICS.md` change, re-proved through every
      IR. Exit: contracts whose responses
      read memory (`strlen`, a decrement that frees at zero) and a
      top-level contract that requires a valid object behind an argument,
      each tested in C, `Lc` and `Cfg`. `Lc` and `Cfg` check only
      `EnvSpec.topLevel`, not the library clauses (`pre`, `allowed`),
      which need the calling unit's edition they do not carry; so for
      the library contracts the lower-IR tests show that the IR takes
      the response unchecked and that the contract's verdict on that
      IR's own shared view is the one C reaches, and the refinement
      proofs carry the C verdict. The valid-object requirement
      on a call in's argument is that `callIn`'s `topLevel` check, on
      the memory after its operations, so an object the same event
      allocates and initialises is seen, and one it frees is not; the
      fixture covers a same-event allocation and a same-event free.
      Since the check is per outcome, a `callIn` whose operations have
      several outcomes (a read that can reveal one object at either of
      two addresses) can be permitted in one and forbidden in another,
      so `CImplementsFrom`'s permission premise is per outcome too: its
      guarantee covers the executions through each outcome the contract
      permits, while `Inv` and `CallAdmits` stay obligations of every
      outcome (`CImplementsFrom` changes with #237 to match), and so
      does `SymAddr` (one target at the entry address in every outcome):
      in `fuMem`, where a read reveals the function at 64 or at 320, an
      entry at 64 the contract permits only in the outcome that reveals
      it there is outside the coverage. Which
      responses are the environment's violation (`envBad`), which have
      no step, and when the placement fallback applies are as main's
      `EnvViolation`, `Step.envBad`, `Step.envPlaceUB` and `EnvRespOK`
      define them (`VerifiedCCSpec/C/Step.lean`, authoritative, with
      `Lc`'s and `Cfg`'s `EnvViolation`, each keeping its own decoder;
      the placement fallback is C's only);
      #237 changes only what their contract check sees (the shared view,
      per outcome, as above). Binding failure after decoding is the
      units' UB (`callInUB`), which `CallAdmits` rules out. The fixtures
      cover a malformed event; a malformed call whose target varies by
      outcome (a read that reveals the `int`-parameter function at 64 or
      at 320) beside one with a fixed target; a malformed return, and,
      with nothing pending, `.unread` beside `.extRet none []`; a `_Bool`
      result of 2 (C's violation beside the two IR returns); and the
      permitted and forbidden versions of a read that cannot place what
      it exposes (from `ep_nested`; in `Lc` and `Cfg`, which have no
      placement fallback, both have no step).
      A top-level guard of this kind checks the shared address range,
      not decoded provenance: decoding resolves an address only to an
      exposed object (`Mem.Cand`), and an entry memory meeting `MInv`
      and `Mem.EnvClosed` can hold a shared, unexposed object there,
      which decodes to empty provenance, so wherever the body needs a
      usable pointer (C17 6.5.3.2p4) it needs a separate decoded-pointer
      fact or a stronger invariant. An address equal both to one past
      one shared object and to the base of the next decodes ambiguously,
      so the requirement is about the modelled decoding and shared
      storage, and the
      concrete foreign provenance of the caller's pointer (C17 6.5.6p8,
      6.5.9p6) stays a caller obligation wherever an exported guarantee
      needs it. The view includes
      every live shared block with a revealed address: objects shared at startup (an exported
      `int ready = 1`, `ExportReach`), unit storage shared by an earlier
      return, and announced foreign blocks. Foreign storage the model
      does not otherwise have is visible only once announced. Today a
      source `.alloc` creates a writable block and carries no permission,
      so a read-only announcement cannot be represented; announcing is a
      premise that the storage is writable; and the target's allocation
      rule (`Open.Ops.alloc`) requires mapped bytes outside the
      read-only ranges it knows (`ReadOnlyAt`: the `.rodata` hull and
      the kept RELRO ranges), so a foreign read-only mapping outside
      them is not detected (`docs/TRUST.md`). That check is separate
      from the theorem's footprint premise (`Open.footprint`, which
      also holds writable image storage and the stack), which constrains
      allocations through the source's `E.imageArea`. So announcing a compacted read-only
      `ByteArray` and an image-resident `static const` literal, with
      checked coverage of the literals' local backing objects, are two
      semantics changes scheduled as prerequisites of the downstream
      borrowed-object bindings (`lean-ffi-proofs` milestone 2), not of
      this exit. They unblock flat objects such as `ByteArray`; a
      borrowed or returned object holding pointers to blocks never
      exposed (a boxed array element) still yields integer bytes on the
      pointer read, so its coverage depends separately on the bridge
      for pointer-containing foreign storage (#24), which does not gate
      the flat-object bindings.
    - **Contract libraries.** A contract library is a set of contracts
      for the functions a header declares, each checked against the
      header's elaborated declaration (`Contract.type`, by
      compatibility), with `EnvSpec` built from disjoint libraries. A
      library carries its own type table, since `Contract.type`'s
      struct, union and enum indices refer to a unit. The compatibility
      check against the header uses the library's own type context.
      Building an `EnvSpec` rebases into the linked program's types the
      contracts the program uses. A used contract may still mention a
      type that no unit has: a unit can take the address of `int f();`
      while the library declares `int f(struct S *)`. So the library's
      types that a used contract needs are imported into a checked
      combined type table, and an unused contract is kept in the
      library's own context. Tests compose
      libraries whose type tables have different indices, and a library
      with a type that no linked unit has.
      Environment operations read and write concrete bytes (a write
      stores `.int v`), so an environment `memcpy` cannot carry a
      pointer's provenance or an indeterminate byte as the C copy
      semantics does. The library's `memcpy` contract is therefore
      restricted: its `pre` requires the source bytes to be fully
      defined and to hold no pointer fragment, a documented "less defined
      than C" point. A fragment of a revealed pointer can have the same
      byte and definedness as integer data, so the contract view keeps a
      per-byte fragment tag (carried by AbiMatch as ghost data, like the
      definedness mask) that `pre` can test, until a provenance- and definedness-preserving copy
      operation exists (a follow-up). The compiled `memcpy` builtin
      covers only the uses its intake accepts (`Slice.checkExpr` and
      `Slice.checkNode`, with `Slice.memcpyLen?` for the size operand,
      authoritative); other copies spelled `memcpy` are ordinary
      external calls, which main already compiles
      (`tests/intake/accept-libc/memcpy.c`), but no contract for them
      preserves provenance and definedness, which waits for that
      follow-up.
      Exit: a glibc library (`malloc`, `calloc`, `free`, `memcpy`,
      `memset`, `strlen`, `puts`, `exit`; its `free` needs #699's
      allocator origin to tell a `malloc` block from announced writable
      static or mapped storage with the same layout, C17 7.22.3.3p2, so
      until that lands the exit uses a restricted profile whose only
      writable announcements are the results of `malloc` and `calloc`:
      no foreign static storage and no other announced mapping) checked against the pinned
      headers (`<stdlib.h>`, `<string.h>` and `<stdio.h>` with their
      transitive closure, in the one shared pinned header tree of the
      EmitC fixtures' prerequisite below, published before this exit), and `SafeStatement` applied to a hello world under it,
      with a witness of a run in which `puts` returns successfully
      after emitting the expected bytes and the process then
      terminates, with no contract violation (a contract that forbids
      `puts`' return but permits an `envStep` with the bytes and `exit`
      would otherwise pass). Safety alone holds even if `puts`' contract
      forbids every response: the run then ends in `envBad` on an
      attempted response, or idles for ever (`Step.envIdle`) with no
      output, so `SafeStatement` alone proves nothing about the output.
    - **Function specifications.** In `VerifiedCCSpec`: `C.CallInTotal`,
      total correctness of one call into the units from the environment:
      no undefined behaviour, no stuck state, no divergence; a matching
      `retOut` meets `post`, a process end (`exit`, `abort`) meets
      `ends`, and a modelled trap (`Beh.trap`, the state `.trapped`,
      from `__builtin_trap()` or a contract-permitted assembly trap)
      meets `trap`, a separate predicate (a specification that permits
      no trap makes covered calls prove traps unreachable); contract
      violations are excused. `toImage` transports the outcomes its
      premises cover: today the slice refuses every `asm` statement
      (`slice.asm`), and until milestone 9's inline-assembly lowering
      and the `AsmContract.allowed` extension (#699) land `toImage` rejects
      bound units with an `asmMemory` block (*Prerequisites*), so its
      traps are the builtin's; `docs/design/IMAGE-CHECK.md`'s outcome
      list has no trap case yet, so #293's PR 2 must add a matched trap,
      met by `trap`, and the image theorem keeps every `asm` block out
      (a register-only `asm volatile ("ud2" ::: "cc")` can trap with
      `asmMemory` false) until it covers the assembly traps it admits. Its
      safety part holds with no progress premise: no finite prefix of
      the call reaches undefined behaviour, but for the environment's
      placement fallback (above), including a prefix that ends
      inside a callback that never returns or after the environment
      idles (`envIdle`, which the source admits even when a contract
      forbids divergence), since `toImage` uses it to discharge
      `compile_safe`'s premise for every source execution. Its totality
      part's premise is that the environment makes progress on the work it
      controls: between control passing to it and its next transfer of
      control back to the units or a terminal state (a process end, or
      an assembly block's silent trap, which `CallInTotal.trap`
      handles as a finite outcome), it takes finitely many steps;
      and each pending operation, an external call or any inline-assembly
      block (`Step.asmIdle` can loop in a register-only block too;
      `asmMemory`, a `memory` clobber or nonempty basic `asm`, decides
      only which blocks can make callbacks), makes
      finitely many callbacks into
      the units and takes finitely many environment turns in all (a
      contract may also rule out an unbounded callback sequence itself),
      so that it reaches its return to the units (`extRet` for an
      external call, `asmRet` for an assembly block; `retOut` is a
      callback's return to foreign code and leaves the call pending) or a process
      end provided every callback returns. The premise is counted per
      depth of nesting (`Sem.InfExec.Progress`), and it separates three
      cases of a callback that does not return: one whose units compute
      for ever is divergence of compiled code, which the statement rules
      out (time spent in callbacks does not count as the environment's);
      one that waits for ever in a deeper foreign operation taking
      infinitely many turns fails the premise and is excused
      (`p_cb_excused`); and an unbounded nesting of foreign operations,
      each calling back once, takes finitely many turns at each depth,
      meets the premise and is ruled out. Without the bound, a pending
      operation could call back forever, each turn finite, and never
      return. `CImplements units E sym spec`
      is for an environment `E` and a specification (`CallSpec`) relating
      the entry (the trace before the call, the ABI arguments, the
      `callIn`'s operations and the memory before them) to the result,
      the memory after the return and the invocation's trace, with
      `ends` and `trap` for permitted process ends and traps. Memory is
      given as `Mem.envView` (private blocks included, as `Contract.pre`
      saw it before #237) until #239 moves `CallSpec` and `CallEntry` to
      #237's shared view (*Memory-aware contracts*). `ImageGuarantee` and
      `CImplements.toImage` (both forms, with the call-local refinement
      theorem and entry coverage, #240) are designed in
      `docs/design/IMAGE-CHECK.md` (#293, which owns them, sections 3–4;
      decision 79:b put them ahead of the rest of this milestone), and
      this section's statements have the shapes its section 3 fixes,
      except where they differ from the landed definitions, which are
      authoritative: `VerifiedCCSpec/C/CallSpec.lean` takes no source
      `cfg` and gives `CallSpec` `Mem.envView`, where section 3 still
      has a `cfg` and shared memory (on #697).
      With them, a user's proof about the frozen AST holds of the image
      without trusting the frontend's elaboration or the compiler. The C semantics stays trusted as the
      meaning of the AST, and a claim about the C source text still needs
      the source-to-AST correspondence, that is, the frontend (*Trusted
      base*). In a new library `VerifiedCCLogic`, importing
      `VerifiedCCSpec` only: function specifications for internal
      functions, reused across units when the body and its resolved
      dependencies are equal: the functions and objects it refers to,
      with their types, the composite types and layouts its type
      references resolve to in the unit, the function's own declaration
      and effective linked properties (its result type, so an empty
      `void f(void)` and `int f(void)` differ, C17 6.9.1p12, and a
      `_Noreturn` from another unit's declaration, 6.7.4p8), every
      unit-table entry the proof reads (a literal object `.str.0` names
      different contents in two units, C17 6.4.5p6; an enum's entry
      fixes its compatible integer type, 6.7.2.2p4), the linked lookup
      facts the proof uses (complete declaration sets, as `ExtDefOK`
      checks every linked declaration of an external against its
      environment definition, so adding `int ext(double);` in another
      unit can make a proved `ext(1)` call UB, C17 6.2.7p2, 6.5.2.2p9;
      and negative lookups, such as no eligible target for a callback),
      the target
      and the unit's
      effective semantic profile (its edition: `ContractOK` selects a
      contract's clauses by the calling unit's profile, so an identical
      wrapper around `ext()` can return 0 under C99 and 1 under C17), and
      the contracts and callee specifications its proof assumes (a
      wrapper proved to return zero under one `EnvSpec` need not under
      another); regression tests show that reuse across editions, and
      across a same-body declaration mismatch, is refused. Otherwise the proof is
      over those dependencies as parameters;
      and `c_exec`, a
      symbolic executor with loop invariants. `C.CallInTotal`,
      `C.CImplements` and `c_exec` are the first exit (above). Exit, after
      the first: with `c_exec`, a read of environment memory under a
      memory-aware top-level contract, with a non-vacuity theorem.
      `toImage` and the loaded-call fixture are #293's exits
      (`docs/design/IMAGE-CHECK.md`, sections 4 and 7).
    - **Compiling a frozen AST.** The frozen-AST compile API (#242)
      and the AST-only image check are designed in, and have landed as,
      `docs/design/IMAGE-CHECK.md`'s PRs 5 and 6 (#483, #648, #662; #293,
      sections 5–6, which owns them:
      the intake inputs and the interim classification, the checks the
      frozen path runs, well-typedness, the accepted configurations, the
      unit record and its tag, replay and the proof identity). This
      milestone keeps the frozen-versus-source parity exit, which needs
      the rest of frontend milestone 16: the frontend's pinned
      elaboration records in the frozen AST the source facts each
      source-only check needs (that a GNU case range was written, a
      member's written alignment specifier, a designator list's written
      order, a folded remainder), this repository runs every check
      itself at the stage the source path runs it, and pruning is keyed
      by the per-definition origins. Exit: on
      the test corpus, its objects' code and data are byte-identical to
      `lean-cc -c` on the same source, and so are their relocations and
      meaningful symbol entries, since two calls to different externals
      can differ only in the relocation target (the unit records differ, since
      `-c` records the source path and working directory). Ordinary
      unpinned `lean-cc -c` preprocesses (with the frontend's built-in
      preprocessor, `docs/TOOLCHAIN.md`; `-c -MD` already writes its
      dependency file from the frontend's reads, #540, while a
      standalone `-M` and the side passes of `-c -H` and
      `-c -save-temps` still run the host preprocessor, `docs/DRIVER.md`)
      against host paths, with no Env
      manifest, while a frozen AST comes from the frontend's built-in
      preprocessor under a pinned environment with logical root names
      (`lean-c-frontend` milestone 16). So the comparison side is
      `lean-cc -c` in a pinned-environment mode that preprocesses with
      the frontend's built-in preprocessor and the same Env manifest,
      giving the same inputs and logical paths, and derives its unit tag
      by #293's rule (logical root and path with the package namespace,
      `docs/design/IMAGE-CHECK.md` section 5), in compilation and replay
      alike, so retained `static` symbols match; ordinary unpinned
      compilation keeps its physical-path tag. That mode builds on the
      driver's built-in-preprocessor path (the pinned-mode part of
      #215) and on the frontend's
      `elaboratePinned`, a prerequisite of this slice; it is not compared
      against ordinary unpinned compilation. In that mode the pinned
      frontend's reads are authoritative for every read of C input: the
      overwrite checks and the dependency output use them (`-MD`
      reusing today's path from the frontend's reads; a standalone `-M`
      moving off the host scan), and options that still need host
      preprocessing (`-save-temps`, `-H`, `-E` through the host) are
      refused, so no flag can select a different translation unit. An object it makes is still a
      source-record object, and today's replay preprocesses unpinned (it
      already runs the built-in frontend in the recorded working
      directory, `withRecordedCwd`), against host paths (`docs/DRIVER.md`), which can
      change `__FILE__` or pick other headers. So its unit record names
      the preprocessing mode, the Env manifest's identity and the identity
      (digest) of the original expected record of source bytes, headers
      and lookups, with the primary source's logical identity. A direct
      `lean-cc -c` has no owning Lean module for the frontend's sidecar
      resolver, so the record also locates both files (the manifest and
      the expected record, by paths relative to the recorded working
      directory, the manifest's directory being the anchor of its
      `package` roots) and replay verifies each against the recorded
      identity; the local binding (`M.local.json`) is re-read on the
      checking host, never compared, as the frontend defines. Replay
      takes those inputs from the record, preprocessing through
      `elaboratePinned` as the compilation did, so a replacement record
      that changes a header or lookup is refused. The
      corpus includes a file that uses `__FILE__`.
    - **Lean-toolchain interop:**
      - `lean-cc` as Lake's C compiler for `extern_lib` and
        `moreLinkObjs` targets, accepting `leanc`'s flags (*Driver*).
        The lakefile selects it per target, through the compiler
        argument of Lake's object-building function. A global `LEAN_CC`
        override is not supported, since it also changes Lake's
        compilation of emitted C and its link commands. The target's
        trace includes `lean-cc`'s digest, so that switching to it, or
        upgrading it, rebuilds the object. Lake's object build does not
        find transitive includes, so the trace also includes the resolved
        headers and the effective preprocessing inputs, and a test edits
        only a header and checks that the object is rebuilt;
      - objects that link under `lld` with the toolchain's sysroot, and
        a standalone image check of an image linked by another driver,
        against unit records. The checked link profile is Lake's default
        link with three changes (and, for a Lake `.so` in #266's first PIC
        slice, a fourth: Lake's shared-link `-Wl,-Bsymbolic` is replaced
        by `-Wl,-Bsymbolic-functions`, as that slice's design D1 does,
        since `DF_SYMBOLIC` is rejected by `Elf.dynamicErrors` and data
        must stay interposable; a mixed `.so` with foreign objects needs
        the follow-up's binding profile instead, which binds calls
        locally without binding function-address references locally, so
        a clang object's `&f` and a non-PIE caller's canonical PLT
        address agree):
        - `-Wl,-z,now` is added, since the PIE check refuses lazy
          binding;
        - `-Wl,--emit-relocs` is added, since the image check reads the
          retained static relocation records (`docs/DRIVER.md`), which
          Lake's link does not keep;
        - section garbage collection is turned off, because the
          theorem's linking premise (`LinkedFrom`) places every modelled
          section of the compiler's output (code and data; `.eh_frame` is
          unwind metadata outside the theorem, decision 63, which the
          checker already reads as opaque foreign pieces, our objects'
          included, retained `.rela.eh_frame` references into checked
          code too, `docs/TRUST.md`, *In the loaded image*), and the link
          model is discard-aware only for whole units: a recorded unit
          `--gc-sections` discards whole is listed and the kept units
          checked (#467, with an `lld` fixture in #490), while a unit
          discarded in part is refused. Lake appends the toolchain's `--gc-sections` after the
          lakefile's arguments, so the wrapper removes it from the
          actual `lld` invocation, or puts `--no-gc-sections` last. The
          exit test checks that an unreferenced compiled section
          survives, and that `-ffunction-sections` and `-fdata-sections`
          really split sections (per-symbol emission is a prerequisite;
          placement and section classification are as main's
          `ImageCheck` and `RawSection.kind` define them), so accepting the flags as
          no-ops cannot pass it. A model of partial-unit discards, with
          its refinement proof, is later work.

        `lld`'s default layout puts read-only sections (`.rodata`,
        `.eh_frame`) before `.text`; which piece orders the link model
        accepts is as main's `Link.lean` defines them (`SecKind.rank`,
        #490, and the segment checks), so this needs a further
        generalisation only for an order the Lake fixture produces that
        main still refuses.

        Source unit records, like frozen-AST ones, record the effective
        code-generation settings, which replay uses. Records in the
        output can be dropped, and `lld` chooses which archive members
        an `extern_lib` contributes. So the wrapper takes the link's
        actual input inventory, archive members included, from `lld`'s
        input-selection trace (`--trace`), and placement from the link map
        (`-Wl,-Map`). Both name a member as `archive(member-name)`, so
        a link that selects a member whose name is ambiguous (two members
        of that name) in an archive that contains `lean-cc` units is
        refused on fresh links and restores, as the driver-managed path
        already does (`docs/DRIVER.md`); a wholly
        foreign archive may repeat member names (the default Lake link
        selects many `libInit.a(Basic.c.o.export)` members), and the
        independent inventory below establishes which archives are wholly
        foreign. The map lists only contributions to output
        sections, so a selected member with no contribution would be
        missing from it. A map does not say which compiler made an
        input, and an object that lost its note would look foreign. So
        the lakefile pattern also keeps an independent inventory, from
        the compile and archive jobs, of the objects `lean-cc` made. The
        wrapper reconciles it with the selected members and requires a
        record for each, as the driver-managed link does, and the
        inventory is kept for checks on cache hits. On a cache restore
        no link runs, so there is no fresh map. The reconciled list of
        selected members, and the section placements `LinkedFrom` needs
        (the section bases the map gave), are therefore cached with the
        image, bound to it and to its link inputs, and a restore without
        them is refused. The cached list is authoritative only as the
        wrapper wrote it after a successful check of that link; on a
        restore the checker also verifies its completeness against the
        independent inventory of `lean-cc` objects (every inventory
        object among the link inputs must be listed or shown not
        selected), since a missing member whose note is absent would
        otherwise pass as foreign code (how it shows non-selection: open
        for #244). On a restore the checker also reconstructs the
        placements from the image's anchors, as the standalone checker
        does (`docs/design/LINKING.md`), and requires them to agree with
        the cached ones. Replay of a source unit (`lean-cc -c`) needs the
        paths its record holds: the source path, working directory and
        include paths (`docs/DRIVER.md`). So cache reuse is bound to
        them: the artifact's trace includes those paths and the hashes of
        the files there, and a restore in a checkout where they are absent
        or differ is not reused but rebuilt and checked fresh. The same
        holds one level down: Lake's `buildO` can reuse a cached object
        whose source contents and trace arguments are identical after a
        move, and a fresh link would then inherit the old paths from its
        note. So the source-object compile job's trace includes the
        recorded paths too, and the move test runs with the object cache
        populated. Frozen
        units have only logical paths and replay anywhere. Tests cover a
        valid restore in the same checkout, a restore after moving the
        checkout (rebuilt, not reused) and the mismatch cases. The default link of a
        Lake executable
        includes the runtime's `PT_TLS` segment, which the image check
        accepts from foreign code since #296 (milestone 9's TLS is needed
        only by C units that use TLS themselves);
      - symbol visibility: `-fvisibility=hidden` and
        `visibility("default")` (`LEAN_EXPORT`), the ELF `st_other`
        bits, and a link-model rule that hidden symbols are not
        preemptible. For executables (non-PIE and PIE) this has landed
        (#245; a unit may give at most one visibility explicitly, so
        `lean-cc -c` refuses `LEAN_EXPORT` beside an explicit
        `visibility("hidden")`, `tests/visibility/run.sh`: a fixture uses
        `-fvisibility=hidden` for the default and `visibility("default")`
        for its export): #469 honours the flag and the default and hidden
        attributes (`protected` and `internal` stay refused), admits
        them in slice intake (`Slice.checkAttrs`) and in `C.Linked.WF`
        (`noFunAttrs`, `noObjAttrs` admit visibility-only attributes;
        `visDef` requires a C unit to define every symbol a unit declares
        hidden and refers to, as `usedSyms` tracks references, which can
        miss one kept only in a typed static initialiser such as
        `_Bool b = &s;`, which `ResolveOK.visDef` checks and the driver
        refuses, `Driver/BoolInit.lean`), proves that resolution erases them
        (`VerifiedCC/C/VisErase.lean`), and checks each hidden name's
        visibility in the image (`ImageCheck.visProblems`); #677 accepts
        a hidden definition the linker made local in a dynamically linked
        executable (the bundled `lld` makes every one `LOCAL HIDDEN`, GNU
        ld one a PLT32 call refers to in a PIE), at the model's address,
        under `ImageCheck.lean`'s conditions (authoritative; it refuses an
        ambiguous local name, `hiddenLocalUnwitnessed`, which a foreign
        archive member with a colliding `static` would meet), so Lake's eager link with `leanc`'s flags passes
        `--check-image`. Hidden is about dynamic export, not
        same-image reachability: a foreign object linked into the same
        executable or shared object can still call a hidden definition,
        and another image handed a hidden function's address can call it
        too, as `CallInTarget` admits for escaped function addresses
        (`docs/C-SEMANTICS.md`). A `callIn` identifies only an address,
        not the caller's image, so entry stays address-based; the by-name
        restriction (no other image resolves a hidden symbol by name)
        lives in the checked link and load resolution. Visibility is not
        an input of `srcOf` or of source startup's shared symbols, which
        is sound for executables (*First exit*); the `-shared` slice below
        makes each unit's effective default visibility (from
        `-fvisibility=`) and its attribute overrides inputs of both the
        source model and the target's interface rules, with the rules for
        interposition and for which symbols the environment can reach, so
        the two sides agree about an unannotated definition compiled with
        `-fvisibility=hidden`, and extends the image check's localised
        definitions to shared objects (refused today, `hiddenLocalized`).
        Besides `C.Linked.WF.visDef` (a compiled definition for each
        referenced hidden external, possibly in another unit), the image
        check requires the defining unit itself to make it hidden
        (`ImageCheck.visProblems`, `hiddenByReference`: a reference
        alone can make GNU ld hide a default definition), as the
        `tests/visibility` fixtures `hinstr.c`/`hdef.c` and
        `dref.c`/`ddef.c` show;
      - shared objects (`-shared` with PIC), with dynamic symbol
        resolution in the link model. The standalone check must accept
        a Lake `.so`. A Lake `.so` linked with the pinned Clang sysroot
        contains `clang_rt.crtbegin.o` and `clang_rt.crtend.o`, which
        the standalone check already handles as foreign code through its
        ordinary initialiser and finaliser checks (`ImageCheck.lean`);
        authenticating the bundled CRT is a prerequisite of the planned
        driver-managed `-shared` link (#266's first PIC slice
        authenticates only the host GCC CRT objects), and any
        authentication the Lake wrapper or the library theorem needs is
        stated with them. Milestone 6's PIC slice
        has landed its reader side: PIC PRs 4a and 4b read and check a
        shared object linked elsewhere (an `ET_DYN` without a program
        interpreter takes the shared-object path, with no executable
        startup symbol, and `ImageCheck.sharedExportProblems` accepts a
        compiled default-visibility function exported at its checked
        address), #304 models the RELRO pages, and #647 (PIC PR 5) states
        the library profile's start (`Link.Profile.lib`). What PIC still
        owes is the library statement after the start (#645) and
        `lean-cc`'s own checked `-shared` link (PIC PR 6b), and the
        standalone check of a `.so` still builds an executable-style link
        (with `_fini` as its placeholder), so a passing check does not by
        itself supply the library profile's handoff; they are prerequisites of both PIC's exit and this
        milestone's `.so` exits, and PIC cannot close waiting on this
        milestone. This milestone adds only the Lake-specific
        integration and compatibility. The executable exit needs no
        RELRO change: the default Lake executable link puts the Lean
        runtime's vtables in `.data.rel.ro`, inside `PT_GNU_RELRO`, and
        the check already accepts foreign objects there that the checked
        units do not mention (#550; the `lake` area's eager fixture
        meets that case); a widening for objects the units do mention
        comes with a fixture that uses them;
      - unwind information: `.eh_frame` for every function, with and
        without `-g`, so that unwinders, `gdb` and `perf` pass through
        compiled frames. CFI is already the default (#657), emitted for
        every function within the backend's limits (none for a
        function whose CFA offset reaches 2^31), and both unwind-table
        modes turned off still give the default's CFI, since the tables
        are always emitted (`docs/DRIVER.md`). The unwind test with `-g`
        needs `-g` to compile, which the driver refuses today, planned
        for milestone 11. So this milestone takes the part of that work
        that `-g` needs, line tables (*Debug information*), and leaves
        variable locations to milestone 11. The Meson default-build test
        (`tests/build-systems/run.sh`, `docs/TESTING.md`) accepts either
        a successful build or a failure in which exactly `-g` is refused
        (`-fPIC` is accepted since PIC PR 6a); the slice that accepts
        `-g` makes a successful build with `-g` in the recorded
        invocations its exit criterion.
        CFI is metadata outside the theorem (decision
        63): `docs/TRUST.md` lists it as unverified, and an unwind test
        unwinds through every compiled frame of the test corpus, with
        and without `-g`;
      - callbacks: indirect calls to function pointers the environment
        supplies (lifting restriction 4). The address of a foreign
        function that is a used linked symbol (`Linked.syms`: declared
        and named in an evaluated expression, not merely declared)
        already has a block (`InitBlock.fnEnv`), which `Mem.IntToFunPtr`
        recovers once exposed at that address, tested beside a
        declaration-only case that needs registration, and
        reuses that block and its contract (C17 6.5.9p6), each invocation
        checked by `ExtCallOK` against the environment's definition, as
        a direct call is;
        any other foreign address has no function block or symbol, so
        it gains its identity, signature and
        contract through a registration that the contract library
        declares (for example a callback type with its contract), and
        that the environment's event announcing the pointer makes. This is
        designed with AbiMatch's callback case.

      The fixture's entry point is marked `visibility("default")`
      explicitly, or compiled with `-DLEAN_EXPORTING`: under
      `-fvisibility=hidden`, `LEAN_EXPORT` expands to nothing without
      that define, and a custom object job does not inherit it.

      Ordinary unpinned `lean-cc -c` already preprocesses with the
      frontend's built-in preprocessor, and its replay already runs it in
      the recorded working directory (`Driver.withReplayCpp`,
      `withRecordedCwd`; `tests/run.sh` compiles with a relative `-Iinc`
      and checks from another directory), so this exit does not wait for
      #215; what #215 still owes is the pinned mode's part.
      Exit: a pinned Lake package whose C file is compiled
      by `lean-cc` under an unmodified Lake links as a PIE with `lld`,
      passes its tests and the standalone image check; `gdb bt` unwinds
      through its frames; with `precompileModules` its shared library
      loads, and the precompiled module calls the C entry point. Lake
      links outside `lean-cc`, so the documented lakefile links through
      a checking wrapper. With `precompileModules`, Lake fetches the
      extern library's shared library through its built-in `dynlib`
      facet, which runs the toolchain's C driver itself. So the pattern
      does not use that facet: the package declares the shared library
      as its own target, whose job links through the wrapper and
      verifies the artifact, fresh or restored, before returning it to
      any consumer. Lake's `Module.recBuildDynlib` builds the `dynlib`
      of every `extern_lib` the package declares, so the precompiled
      fixture declares no `extern_lib`: its C objects reach the module
      library only through the checked target. Fresh executable links
      have the same problem: `LeanExe.recBuildExe` links through
      `buildLeanExeSync`, which calls `getLeanCc`, so the fixture's
      executable is a custom link target that links through the wrapper
      (with the checked link profile, section GC disabled, and the
      selection and placement data the verification job needs), not a
      `lean_exe`. If the pinned Lake has no supported way to make
      `precompileModules` use that target, the exit is narrowed to
      executables plus a standalone shared-library fixture that the
      package links through the wrapper and loads itself, the
      `precompileModules` load-path test is deferred, and a Lake change
      is drafted for the human. The wrapper runs the standalone
      check on the executable or shared library before Lake sees the
      artifact, so a mismatch fails the link and nothing loads the
      library (Testing item 6). The standalone check reads `lean-cc`
      unit records; for a link whose verified units are clang-built
      `verified_extern` units, the wrapper has a mode that runs that
      consumer's clang-level audit in place of it, and for a mixed link
      both, the clang-level audit and the standalone `lvcc` check, before
      a fresh or restored artifact reaches Lake, on fresh links and
      restores (a `[from verified_extern]` request). For a mixed shared
      library, the `lvcc` check treats the clang-built objects as foreign;
      the standalone check already accepts an externally linked `.so`
      with foreign objects (`tests/link-image.sh`'s `-nostartfiles`
      case), while the planned driver-managed `-shared` profile (#266's
      first PIC slice) refuses every foreign input object but the
      authenticated CRT, so the follow-up binding profile above, tied to
      the guarantees the mixed exit claims, is a further prerequisite
      of the mixed `.so` exit, separate from the
      audit hook and the load-scope handoff. A module library's
      `lvcc` references can need load-time providers (earlier libraries
      in an importer's load order, not link inputs); making the
      importer gate's resolution of the actual ordered load scope
      evidence for the theorem's linking premise is a further `[from
      verified_extern]` request (its milestone 8), outside this
      milestone's exit, which keeps such references out of the `lvcc`
      check until it lands. This repository
      ships a generic audit hook for those modes; the clang-level audit
      itself is `verified_extern`'s (its milestone 1), a prerequisite
      of the modes' end-to-end tests only, so neither the first exit
      nor the clang guarantee waits for the image work; the later
      exits (the checked PIE and `.so` exits) keep their image
      prerequisites. Lake can also restore an artifact from
      its cache without linking. So the artifact's trace includes the
      checker, the wrapper and the verification inputs, and a restored
      artifact is checked again before Lake can load it. For executables
      the wrapper is not enough: Lake's executable build returns a
      restored executable directly, without linking. So an executable is
      checked by its own verification job. `lake exe` on the pinned Lake
      fetches the built-in executable facet and runs the returned path
      at once, a cache hit included, so it does not wait for that job.
      The supported launch is therefore a checked one: a package script
      that builds the verification job and runs the executable only
      after it succeeds, and the fixture's test runner depends on that
      job. Plain `lake exe` is documented as unchecked, and a Lake hook
      that gates it is drafted for the human with the other Lake change.
      Tests plant a mismatch, on a fresh link and on a cache hit, for an
      executable (through the checked launch) and for a library (the
      `precompileModules` library, or the standalone fixture under the
      narrowed exit), and check that the artifact is never run or
      loaded.
    - **Lean's emitted C** (EmitC output, ordinary C against `lean.h`) is
      a tracker target from the start of the milestone. Lake's built-in
      `c.o.export` and `c.o.noexport` jobs use the toolchain's compiler,
      not the per-target selection above, and a global `LEAN_CC` override
      is not supported. So the fixture's lakefile takes each module's
      emitted C from its `c` facet, compiles it with `lean-cc` in its
      own object targets, and links the test executable from those
      objects and the runtime through the checking wrapper, in place of
      Lake's default objects. EmitC writes declarations with empty
      parameter lists (`void lean_initialize_runtime_module();`), which
      in the default GNU17 dialect are not prototypes, and
      `Slice.checkFunType` refuses them. So intake of a function declared
      without a prototype, called with no arguments and defined with no
      parameters, is a prerequisite (*Prerequisites*), tested on the
      unmodified emitted C of the fixture and of milestone 12's
      bootstrap. Relaxing the intake is not enough when the definition is
      foreign (`lean_initialize_runtime_module` is the runtime's): no
      compiled unit supplies a prototype, so neither the call's C type
      nor its IR call type is known. AbiMatch removed `Open.extOf` and
      the target's signature inventory (PR C2c, `docs/design/ABI-MATCH.md`): the
      image check inventories foreign functions by name (`Iface.extNames`,
      from the source declarations), and call types come from the source.
      So the foreign signature comes from a checked source and enters on
      the source side: the checked prototype completes the declaration
      the unit already has, which gives the call's C and IR call types,
      and the name stays in `Iface.extNames`. Until PR C3 the production
      checker also needs arity metadata, derived as `CUnit.foreignOf`
      and checked as `arityProblems` and `Link.link`'s `noArity` define
      (authoritative), so the completed declaration must feed that
      derivation too. Link metadata and call types are separate: a link
      can succeed through another unit's prototype, so the test checks
      the completed call type at each call node, not link success; no new
      full-signature input is needed. The pinned `lean.h` does not
      declare `lean_initialize_runtime_module`, and the Lean runtime's
      contracts belong downstream (*Components*), so the emitted-C
      fixture pins a small table of runtime entry prototypes as fixture
      data, kept with the fixture here and passed through the generic
      interface for foreign prototypes, which completes the unit's
      declarations before intake. Re-elaborating the C does not recover
      the table, so the completion input (the table's digest, with the
      table) is part of the unit record, verified on replay, and part of
      the object's trace, so a changed table invalidates cached objects; nothing in the compiler itself knows
      about Lean's runtime. Its source
      is the pinned Lean commit's runtime definitions (for
      `lean_initialize_runtime_module`, its `extern "C"` definition in
      `src/runtime/init_module.cpp`), each entry citing file and line;
      the symbol in the runtime archive confirms the name only. It lands with this slice, before both this
      exit and milestone 12's bootstrap. EmitC also emits static string objects with a
      flexible-array initialiser (`.m_data = "hello"` in a
      `lean_string_object`), even for a one-line `IO.println`. The
      pinned frontend elaborates it (kim-em/lean-c-frontend#214,
      `GlobalInit.flexCount`), and the intake refuses it (`slice.init`,
      `flexCount ≠ 0`). Static flexible-array initialisers are a
      prerequisite too: object sizing, intake and verified lowering here. Exit: the emitted C of a pinned small Lean
      package compiles with `lean-cc` this way, the link inventory shows a
      `lean-cc` unit record for every emitted-C object, and the package's
      tests pass. Milestone 12's bootstrap test is the
      large form.
    - **Prerequisites** (of the exits after the first; the first exit
      needs none of them):
      - the later repin to the frontend commit that completes milestone
        16, which the exits that consume kim-em/lean-c-frontend#200's
        outstanding deliverables need (the occurrence list with origins,
        `elaboratePinned`, the sidecar resolver); its acceptance includes
        the same resolved `hardwarefloat` revision as the frontend
        revision it consumes. The first repin has landed: #294 moved the
        `CFrontend` pin to the published frontend `main` (`521a0a90`,
        the `LeanCFrontend` package, modules and AST namespace of
        kim-em/lean-c-frontend#221) and `lean-verified-asm` to its `main`,
        ending #253's compatibility branch, and #568 moved the frontend
        on to `92db4912`, which still lacks those deliverables. Kraken
        stays on `integration` (the commit asm `main` pins) until a
        compatible revision off it exists, upstream `main` with the
        toolchain and the consumers' changes or a published
        `kim-em/kraken` release branch; moving Kraken is a separate,
        later PR, under the dependency exception `docs/TOOLCHAIN.md`
        records, not a prerequisite of either repin;
      - stack-argument lowering, incoming and outgoing, with `Bounds`'
        six-argument limit lifted (`docs/design/ABI-MATCH.md` leaves
        both in place), for the bootstrap: the generated
        `Driver/CheckImage.c` defines `Driver_CheckImage_checkPath`
        with nine pointer parameters (three on the stack), and the
        regression uses that generated signature. Foreign calls above six
        arguments also meet `Linked.wfErrors`' six-argument ceiling
        (`LinkError.arity`, as `Link.lean` defines it; a complete, used
        prototype supplies the metadata `noArity` asks for) and the legacy
        `X64.Boundary.arity` premise of the open path, the blockers of
        this witness; PR C3 removes the ceiling (with `noArity`) and #552 the premise
        (`docs/design/ABI-MATCH.md`), a further prerequisite
        of the checked bootstrap: the generated `Driver/VisAttr.c` calls
        the runtime's `lean_apply_11` with twelve arguments, exercised
        beside the compiled-to-compiled witness;
      - `void *` values in parameters, locals and results, and
        object-pointer cast intake and lowering, for the EmitC fixtures,
        small ones included (`lean_alloc_small_object` keeps
        `mi_malloc`'s `void *` result in a local, reached through
        `lean_io_result_mk_ok`, which also reaches `lean_to_ctor`'s
        `lean_object *` to `lean_ctor_object *` cast): `void *` and the
        conversions to and from it landed in #221 (`Slice.ptrToPtrConv`,
        with `Slice.checkBackCast`'s conservative forms for conversions to
        structure pointers, which accept a pointer read from a
        parameter), but `lean_to_ctor`'s direct cast still fails intake:
        the pinned `lean_object` is 4-byte aligned and `lean_ctor_object`
        8-byte aligned, and `Slice.checkCompCast` refuses an
        alignment-increasing conversion to a structure pointer whatever
        the value (issue #361). Admitting that cast for a suitably
        aligned value (C17 6.3.2.3p7, 6.7.2.1p15) is a prerequisite of
        the unmodified-header fixtures, small ones included, and so is
        admitting the scalar-pointee conversions `Slice.checkBackCast`
        refuses (authoritative), which the retained
        `lean_alloc_ctor_memory` under the pinned mimalloc profile and
        EmitC's `UInt16`, `UInt32` and `UInt64` constructor-field
        accessors reach; the fixture exercises the unchanged allocation
        helper;
      - AbiMatch (decision 50:b): more than six arguments, stack
        arguments, and callbacks through environment function pointers
        are its cases; outbound calls through an address the environment
        registered need the registration visible to outbound matching,
        which today resolves `extCall` through the static link-symbol map
        (`docs/design/ABI-MATCH.md`), a scheduled AbiMatch change required
        before coverage of those calls is claimed;
      - typed blocks (decision 51:a): flexible array members, bit-field
        intake, and environment blocks with no declared type; C that
        reinterprets object bytes needs the profile without strict
        aliasing; and packed-member intake and lowering (`Slice.compShallowOk`
        rejects packed composites today), for the milestone 12 bootstrap
        on v4.38.0-rc1, whose library C stores through `lean.h`'s packed
        `lean_unaligned_uint64.m_val` (`ByteArray.usetUInt64LE`, used by
        `BigNat.set`), though the small EmitC fixture need not exercise it;
        and verified bit-field loads and stores (milestone 4) for the
        small EmitC fixture too, since `lean_io_result_mk_ok` reaches
        `lean_set_st_header`'s `m_tag` and `m_other` stores and
        `lean_io_result_is_ok` and `lean_io_result_is_error` reach
        `lean_ptr_tag`'s `m_tag` read, which the intake and lowering
        reject today;
      - milestone 6's PIC slice, for the `.so` exits: the library
        statement after the start (#645; its start, PIC PR 5, landed in
        #647) and the checked `-shared` link (PIC PR 6b); PIE (#150, #169, #187), the
        shared-object reader (PIC PRs 4a, 4b), the RELRO pages (#304,
        #550) and `-fPIC` objects for executables (PIC PR 6a), which the
        Lake PIE link needs, have landed;
      - #36 (restriction 10), lifted with AbiMatch's memory snapshots
        at boundary events (decision 61), with no separate statement
        conjunct. The memory at `retOut` is part of the matched events,
        which gives `toImage` its facts about memory after a return; that
        snapshot part has landed (#493: `C.Event.retOut` carries a
        `Snapshot` through every IR and the target; at the source,
        `Mem.SnapOK` constrains only the live shared bytes, the flat IR
        relates it by `SnapAt`, and AbiMatch equates the source event's
        snapshot to the machine's whole data memory, so `toImage` must
        preserve that exact event matching). The
        snapshot alone does not cover what the environment does after
        the last top-level return. Lifting restriction 10 in full also
        needs top-level environment steps under `EnvSpec.topLevel`
        (FOLLOWUP-7) in every IR and the target, with their refinement
        proof; the C-level step and its lifetime update (retiring a block
        Lean frees between calls, so a reused address is a new block) come
        first, as a prerequisite of the downstream borrowed-binding exits,
        separately from transporting the step through the IRs and target;
      - the generated-unit expected-record update step
        (kim-em/lean-c-frontend#200): for each generated unit, the
        consuming build runs the frontend's update command right after
        source generation and after the verified-header selection (the pinned header tree
        below),
        writing the record as an unchecked-in build output that the
        compile then checks; it is a prerequisite of the emitted-C exit
        and milestone 12's bootstrap, owned here;
      - for the milestone 12 bootstrap on rc1, a pinned wide-integer
        choice: `Init.Data.Nat.Big`'s emitted C calls `lean_uint64_mul_hi`
        and `lean_uint64_div_wide`, which the pinned `lean.h` implements
        with `__uint128_t` when `__SIZEOF_INT128__` is defined, and the
        intake refuses 128-bit integers, so either verified 128-bit
        support or a pinned bootstrap profile that leaves the macro
        undefined and selects the header's 64-bit fallbacks, exercised on
        the generated `BigNat` code;
      - milestone 9's atomics, for C that includes `<stdatomic.h>`, and
        its TLS for C units that use TLS themselves (the runtime's
        `PT_TLS` in Lake's default link is accepted since #296);
        atomic structure members' C-level semantics and intake, earlier,
        for `lean-ffi-proofs` milestone 2's `lean.h` smoke test, which
        retains `lean_thunk_get` (it reads the atomic `m_value` member,
        and calls `lean_to_thunk`, whose `lean_object *` to
        `lean_thunk_object *` cast increases alignment from 4 to 8 bytes
        and is refused by `Slice.checkCompCast`, so it also needs source
        admission there, the same cast rule as `lean_to_ctor`'s above;
        the source rules for the atomic scalar member load already exist,
        `Red.member` with `AtomicStep.load`, so what remains is the
        intake, with an admission regression that loads a non-null
        `m_value`), a `clang` gate; for the milestone 12 bootstrap on rc1 also their
        initialisation and lowering (`lean_once_cell_t`
        globals initialised with `LEAN_ONCE_CELL_INITIALIZER` have two
        `_Atomic(int)` members, which `Slice.memberOk` and
        `Slice.linkFree` reject);
      - milestone 9's inline-assembly lowering with AbiMatch cases for
        assembly entry, steps and return, and the memory-aware
        extension of `AsmContract.allowed` with the shared state (#699,
        deferred from #237; it sees the global trace, the block's inputs
        and its own history only today, so it cannot state a callee's
        precondition on the current shared state that no input or
        history shows), before `toImage` covers callbacks from a
        pending assembly block; until both land the image corollary
        rejects bound units with a block for which `asmMemory` holds
        (the only kind `asmRespOK` lets call back,
        `docs/design/IMAGE-CHECK.md`, section 4);
      - tagged scalar pointer–integer conversions (`lean_box`,
        `lean_unbox`, `lean_is_scalar` in `lean.h`; even a minimal EmitC
        module initialiser calls `lean_box(0)`): their intake and
        lowering landed in #671 (`Slice.checkConv`, both directions, and
        `Slice.checkStaticInit` for integer-to-pointer casts in static
        initialisers, `tests/intake/accept/ptr-int.c`), so what remains is
        the unmodified-header tagged-scalar fixture, for the small
        emitted-C fixture and the milestone 12 bootstrap; a generated
        static constructor object with `LEAN_SCALAR_PTR_LITERAL` payload
        words (`Driver.ToolArgs.cppTable`'s
        `LEAN_SCALAR_PTR_LITERAL(2, 1, 1, 0, 0, 0, 0, 0)`) still meets
        `Slice.checkGlobal`'s flexible-array initialiser guard (its
        elements fill `lean_ctor_object.m_objs`), the static
        flexible-array prerequisite below, and stays a regression case
        for the payload bytes;
      - declarations without a prototype in the intake, with foreign
        signatures from this milestone's runtime entry prototype table
        (*Lean's emitted C*), static flexible-array initialisers, and
        function-pointer erasure to `void *` and its preservation across
        the runtime boundary (EmitC's `lean_alloc_closure((void *)fn,
        ...)` for partial applications, which the intake's pointer
        conversion rule refuses), and typed function-pointer arguments
        passed out to foreign code with the matching foreign-to-compiled
        entry (the emitted `main` passes `&run_main` to the runtime's
        `lean_run_main`, which `Slice.checkFunType` refuses today and which
        neither erasure nor environment-supplied pointers cover), tested
        with the unmodified emitted `main` (the default rc1 runtime's
        `lean_run_main` runs `run_main` on a new thread through
        `run_with_thread_stack` unless `LEAN_MAIN_USE_THREAD=0`, a thread
        start the sequential theorem excludes, so the default launch is a
        smoke test only, and the theorem-covered callback fixture runs
        under a pinned sequential runtime profile with
        `LEAN_MAIN_USE_THREAD=0`), for EmitC's output (*Lean's
        emitted C*; `leanc`'s flags compile it with `-fPIC`, and #266's
        first PIC slice refuses taking the external `run_main`'s address,
        so the emitted-C executable jobs are pinned to `-fPIE` until that
        refusal is lifted);
      - `noreturn` declarations in the intake: `lean.h` declares the
        `lean_internal_panic*` functions `LEAN_NORETURN`
        (`__attribute__((noreturn))`), and `Slice.checkFunction` refuses
        `f.noreturn` even on a declaration without a body, once the
        retained unit refers to it (an unused declaration is not
        checked), so a unit that calls one fails, as does any unit that
        includes the unmodified header for its atomic types
        (`[profile.atomics]`, below). The semantics already makes a return
        from such a function undefined (`Step.extRetNoreturnUB` for an
        environment one; which returns reach it and which are `envBad`
        or have no step are as `Step.lean` defines, and the slice's
        fixture keeps a malformed-return control); this slice accepts noreturn declarations and
        calls through every IR with their proofs, tested against the
        unmodified pinned `lean.h`;
      - the EmitC fixtures' header search profile, pinned, with the
        system role for `lean.h`'s root (rc1 `leanc --print-cflags`
        passes it with `-I`, and `lean.h` does not mark itself), so
        pruning removes unused helpers such as `lean_float_array_uget`
        and the small fixture does not wait for `double *` support; if it uses
        rc1 `leanc`'s bundled `include/clang` root, that needs
        an intake exception for the bundled `<stddef.h>`'s `max_align_t`
        spelling (today's exception matches GCC's only); otherwise the
        profile names a compatible root;
      - `<math.h>` for C that includes `lean.h`. Unless all four Clang
        elementwise min/max builtins are advertised, `lean.h` includes
        it, and the toolchain's bundled sysroot lacks it. The fixtures
        take it from a pinned external header root, the host's glibc
        headers, hashed (decision 64). Hashing detects drift but cannot
        supply the expected headers on another host or after a runner
        image update, so CI provisions the pinned tree (the transitive
        set `<math.h>` reaches, `bits/` headers included, the full
        glibc set the `lean.h` profiles of this repository's and
        `lean-ffi-proofs`' fixtures reach, including what the bundled
        Clang `<stdint.h>` and `<limits.h>` reach through
        `#include_next`, and the closures of `<stdlib.h>`, `<string.h>`
        and `<stdio.h>` the contract-library exit checks against, from a
        pinned package version fetched by hash), as for any pinned CI
        input: one shared header artifact, published (package and hash)
        before the first exit that consumes it (the contract-library
        exit and the source-level EmitC fixtures, then the image exits), since
        `lean-ffi-proofs` milestone 2 provisions the same tree (a `[from
        lean-ffi-proofs]` request); a
        local host whose headers differ gets the error naming the file.
        The fixtures select the frontend's pragma-free `math.h` overlay
        variant (only `isnan` and `signbit`, kim-em/lean-c-frontend#200),
        a prerequisite of the emitted-C and bootstrap fixtures when the
        elementwise builtins are not advertised, since the standard
        overlay's helpers carry pragmas the intake rejects. Ordinary
        unpinned `lean-cc -c` already reads the frontend's virtual
        headers (the standard `<math.h>` overlay, through `Env.lookup`),
        but has no Env manifest to select the pragma-free variant
        reproducibly, so these builds use the
        pinned-environment built-in-preprocessor mode (#215's pinned
        part and the
        frontend's `elaboratePinned`) with an Env manifest that enables
        the overlay, a prerequisite of the same fixtures. The fallback, `isnan` and
        `signbit` from the floats slice, is tested. Advertising the
        builtins instead would need both the frontend's optional support
        (frontend milestone 16) and lowering here;
      - `-fstack-clash-protection` is accepted before milestone 11
        under the dated exception in *Hardening options* (decision 62).
    - **Open for the implementing PRs** (implementation decisions, not
      design; each is settled in the PR of the issue named):
      - Testing item 1 (round 27): interpreter verdicts count only for
        calls with a stated correspondence to `EnvSpec` (the `dt_*`
        adapter's first); corpus cases calling libc directly are
        reported as lacking interpreter coverage;
      - AbiMatch (round 24): the registration slice keeps a registered
        callee distinct from the innermost callback's return address (or
        distinguishes the two transfers otherwise), since `callOut` is
        suppressed when the destination equals that return address;
      - #243 (driver as Lake's compiler): `__has_include` probes of a
        header that is never included change the compiled branch but not
        `-M`'s list, so the object trace needs the probe results (or the
        preprocessed input), with a probe-only header test;
      - #243: the custom-target fixture has no `lean_exe`, so `lake exe`
        reports an unknown executable; the docs name the checked script
        as its launch command and scope the unchecked-`lake exe` warning
        to packages that use `lean_exe`;
      - #245 (visibility): the executable test of a foreign object
        calling a hidden `lean-cc` function in the same image exists
        (`tests/visibility/foreign.c`); the shared-object variant comes
        with the `-shared` slice. The inih harness
        assertion today accepts a build or any clean refusal:
        visibility (#469), `void *` with its object-pointer conversions
        (#221) and the `""` array initialisers (#226) have landed, so it
        requires the intake's
        refusal of the function-pointer parameters until function-pointer
        intake and indirect-call lowering land, then the refusal of
        `(ini_reader)fgets` until that cast's lowering lands, then the
        `slice.string` refusal of `ini.c`'s literals until string-literal
        intake and lowering land, then the uninitialised-aggregate refusal until that
        slice lands (the gate selects the expected refusal from the
        prerequisites still missing; the `""` array initialisers are
        accepted since #226), and only
        once all four have landed a successful build that passes the project's own tests, as
        Testing item 3 requires (this milestone's); a runner that tests
        the `lean-cc` build against untouched pinned baselines (inih's own
        script calls `gcc` and rewrites them; round 23);
      - #249: the provisioned glibc tree sits behind the frontend's
        `math.h` overlay (which wraps glibc through `#include_next`), in
        the same search order on replay, so `isnan` keeps the overlay's
        definition;
      - #242 (round 21), for the parity exit: the folded-remainder and
        static `_Bool` initialiser checks join the pre-pruning group,
        covered by the rejection-parity test;
      - #243 and #249 (round 21): `docs/SOURCES.md` entries for the
        pinned Lake and EmitC sources the plan relies on;
      - #249 (emitted C): how the runtime entry prototype table is
        checked against the pinned runtime source, and a
        `docs/SOURCES.md` entry for the pinned runtime files and their
        purpose, added before the table is built;
      - #243: wiring the checked shared library onto the
        `precompileModules` load path through the pinned Lake's
        `moreLinkLibs` (`Module.recBuildDynlib` fetches
        `mod.lib.moreLinkLibs`, and `mkLoadOrder` loads each `Dynlib`
        dependency before its consumer), keeping the load-path test as
        an exit criterion; the narrowed exit applies only if that hook
        cannot carry the checked target.
    - A function-level compiler theorem stated against Kraken's own
      call specifications (a C specification gives a Kraken
      `CallSpec`, for any caller, beyond `CImplements.toImage` and the
      call-local refinement theorem #293 does require for
      loaded machine code) would be new text in
      `VerifiedCCSpec/Correctness.lean`. It is not part of this
      milestone, and waits for the human.

## Definition of done

- Both main theorems, and the concurrency theorem, are proved with only
  the standard axioms, and checked by an independent kernel.
- `docs/COMPLETENESS.md` accounts for every error branch.
- Every item in Testing passes, including the performance targets.
- These documents are complete:
  - `docs/C-SEMANTICS.md` and `docs/TARGET-SEMANTICS.md`;
  - `docs/TRUST.md`, `docs/COMPLETENESS.md` and `docs/OPTIMISATIONS.md`;
  - `docs/TOOLCHAIN.md`, `docs/SOURCES.md` and `docs/PROFILE.md`;
  - `tests/MANIFEST`.

  `README.md` explains how to build the compiler, use it, run the tests,
  and audit the theorems.
