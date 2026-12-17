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
  - **Toolchain: `leanprover/lean4:v4.38.0-rc1`** (since #253). This
    checkout and the revisions of the other three repositories it pins
    (`lean-c-frontend`, `lean-verified-asm`, `lean-hardware-float`)
    and Kraken use this same toolchain, so everything builds in one
    process; #253 kept the old `CFrontend` pin, so consuming the
    frontend's published `main` waits for the CFrontend repin, and
    consuming its outstanding milestone 16 API (`elaboratePinned`, the
    occurrence origins) waits for the later repin to the frontend commit
    that completes milestone 16 (`docs/TOOLCHAIN.md`).
    - Upstream Kraken `main` is on an older nightly. Until it moves, take
      Kraken from the `integration` branch of `kim-em/kraken`, at the
      commit `docs/TOOLCHAIN.md` pins. That branch grew from the
      `bump/v4.37.0-rc2` toolchain-bump branch; the pinned commit,
      `35c1bf14`, includes its v4.38.0-rc1 bump and the matching
      `hardwarefloat` pin.
      Move off `integration` (a separate PR, not the CFrontend repin)
      only to upstream `main` once it is on the current toolchain and has
      every change the consumers need, or to a published `kim-em/kraken`
      release branch with them, a recorded exception in
      `docs/TOOLCHAIN.md`.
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
  - `.github/workflows/ci.yml` runs on every push and PR, on
    `ubuntu-latest` (x86-64). It installs elan from `lean-toolchain`,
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
  decrement that frees at zero. Unshared memory stays invisible to
  contracts, so the compiler keeps its freedom over it.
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
  `CFrontend.Interp`, which has bounded all-orders exploration and UB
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
    - Temporary exception (decision 62, 2026-12-17): until milestone 11,
      `lean-cc` accepts the flag, because `leanc` always passes it, and
      emits no stack probes for it. The probes the compiler already
      emits are kept: frames grow in probed steps no larger than the
      guard page, which the *Finite stack* argument uses. Stack
      exhaustion stays a witnessed fault under the theorem, so no
      guarantee is lost; what waits is the flag's own guarantee above.
      The PR that accepts the flag lists the exception in `docs/TRUST.md`
      and moves the flag out of `docs/DRIVER.md`'s refused list, and in
      the same change replaces the rejection assertion in
      `tests/driver/flags.sh` with a test of the temporary acceptance. The
      exception ends when milestone 11 gives the guarantee.
  - `-fcf-protection`: the CET targets and the ELF GNU property bits match
    the selected IBT or shadow-stack mode. A property note alone does not
    enforce CET.
  - `-D_FORTIFY_SOURCE`: through the object-size builtins above.
- **Debug information:**
  - `-g` emits line information, plus CFI through the asm library's frame
    blocks, so that `gdb` and `backtrace()` unwind through every frame.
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
  that `lean-cc` can be Lake's C compiler (milestone 14). `-O3` means
  `-O2`;
- the hardening options above;
- `--version`, `-dumpversion`, `-dumpmachine`, `-print-file-name` and
  `-print-prog-name`, all answered honestly;
- response files (`@file`);
- C, assembly, object and archive inputs in link order.

Flags that don't affect semantics are accepted and ignored. Anything that
would change semantics is rejected.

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
   - From milestone 14, the emitted C of a pinned Lean package is a
     software-tracker target (`docs/TRACKER.md`), so what blocks it is
     visible before this test can run.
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
- `lean-verified-asm` and `lean-verified-c-compiler` build against the
  `kim-em/kraken` branch that *Ground rules* names, which the human prepares
  outside this process. If that branch doesn't exist yet or doesn't build,
  treat Kraken as a dependency that isn't ready, as above.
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
| `lean-verified-c-compiler` 14, slices that do not consume the frozen-AST API (memory-aware contracts, contract libraries, foreign storage announcements, the source FOLLOWUP-7 step, and compiler-side `toImage` with its loaded-call fixture over post-intake units) | nothing from another repository |
| `lean-verified-c-compiler` 14, the exits that consume the frontend's frozen-AST or pinned-elaboration API (the frozen-unit, emitted-C and parity exits, and the image replay of frozen ASTs; not the ordinary Lake PIE exit, whose source unit records replay unpinned, nor the inih exit, which needs only the visibility and ordinary intake and lowering rows above) | `lean-c-frontend` 16, which is only in part on its `main` (#225 has the pinned environment and the freeze), so the exits that use the outstanding kim-em/lean-c-frontend#200 deliverables (the occurrence list with origins, `elaboratePinned` with its source facts, the sidecar resolver and revalidation) need a later repin to the frontend commit that completes milestone 16, not the published freeze alone; for the emitted-C exit (and milestone 12's bootstrap), also the frontend's elaboration of GNU static flexible-array initialisers (kim-em/lean-c-frontend#214), landed and pinned; the lvcc CFrontend repin PR (to be opened) |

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
   example. Milestone 14 adds the remaining flags that Lake and `leanc`
   pass, the combined Lake integration and its exit tests. The pinned
   Meson project (inih) needs `-fvisibility=hidden`
   (`docs/TESTING.md`), which milestone 14 schedules, so this
   milestone's exit for it is a clean rejection naming the flag; its
   passing build is part of milestone 14's exit, and needs function-pointer
   intake and indirect-call lowering as well as visibility (pinned inih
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
   and `void *` values in parameters, locals and results
   (`ini_parse_stream` takes `void *` parameters, refused independently
   of the rest, `docs/design/SLICES.md`), and uninitialised aggregate
   locals (`ini_parse_string` declares `ini_parse_string_ctx ctx;` and
   assigns both fields before use, which `Slice.checkCompInit` refuses),
   and automatic array initialisation from string literals
   (`ini_parse_stream` initialises `section` and `prev_name` with `""`,
   which `Slice.checkInitStep` refuses independently of retained
   literal objects), and object-pointer conversions to and from `void *`
   (`ini_reader_string` casts `stream` to `ini_parse_string_ctx *`, and
   `ini_parse_string` passes `&ctx` to a `void *` parameter, which
   `Slice.checkConv` refuses independently of type admission), so the
   gate switches to success only when all eight, with that
   cast's lowering, have landed. Linking `(ini_reader)fgets` takes a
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
   and prerequisites of its exit.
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
    the concurrent per-call corollary). Its safety part is unconditional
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
    is specific to Lean's runtime.
    - **First exit: the C-level part** (#239's `C.CallInTotal` and
      `C.CImplements`, #241's `VerifiedCCLogic` and `c_exec`; requested
      in #261). These are statements and proof tools about C units in
      the C semantics, and nothing in them mentions an image, so they are
      published first, as this milestone's first exit, before `toImage`,
      the AST-only image check, the checked link profile, PIE and PIC
      (milestone 6), foreign TLS (milestone 9) and the image startup
      obligation (startup safety for every matching `ImageStart`), none
      of which they need; consumers still prove the source `C.StartupOK`
      for their units (below). `lean-ffi-proofs` milestone 1 and
      `verified_extern`'s `clang` level (its milestone 1) need only this
      exit; the C-level slices after it (memory-aware contracts, contract
      libraries, foreign storage announcements, and a checked
      source-only admission of retained string literals, for
      `lean-ffi-proofs` milestone 3's ByteArray map, before literal
      lowering) are prerequisites of
      later `clang`-level bindings (borrowed objects and on) and do not
      wait for `toImage`; the image-only rest of the milestone is `verified_extern`'s `lvcc` level
      (its milestone 8), and so is #239's `ImageGuarantee`, which comes
      with `toImage`. Memory-aware contracts and contract libraries
      are not prerequisites of the first exit: scalar specifications use
      today's contracts, and the specifications that read environment
      memory follow when the memory-aware slice lands. A scalar entry
      gate admits a `callIn` only when its operations leave a legal
      placement for each parameter (otherwise `BindParams` fails and
      `callInUB` fires before the body). Placement depends on the full
      post-decoding source memory, private blocks included, which a
      top-level contract's shared view does not show, so this exit also
      supplies a checked admission check over that full state, which
      consumers' coverage proofs use (a `[from lean-ffi-proofs]`
      request); that admission restriction is
      part of the scalar proofs' premise,
      separate from backend acceptance. From the source-only literal
      slice, two predicates are distinct: source admission (the checked
      intake result `FrozenUnits` and the `clang` certificate state,
      which admits a retained literal) and backend acceptance (the slice
      check that the frozen compile path and the totality theorem's
      compilation premise use, which refuses it until lowering lands),
      so a `clang`-eligible unit is not thereby an accepted `lvcc` input.
      The scalar premise is likewise separate from the machine-stack
      headroom premise. The first exit
      includes the invariant-relative forms its consumers need, since
      arguments and shared entry memory cannot express a precondition on
      a private `static` (a divisor an earlier call initialises):
      `C.CImplementsFrom units E Inv sym spec`, which proves the call from
      every state satisfying a private-state invariant `Inv` at an
      admitted entry, callbacks included, and preserves `Inv`. Since a
      callback can enter before the outer call returns, while the outer
      call has `Inv` temporarily broken (a private `static` cleared, then
      restored), each proof also establishes `Inv` at every point where it
      lets control pass to the environment with a callback admissible
      (each external call and memory-touching assembly block it makes), so
      a nested entry starts from `Inv`; and
      `StartupEstablishes units Inv`, that source startup establishes it.
      Both are C-level statements. The trace-aware form (`ends` as a
      predicate on the invocation's trace, carried by `CallInTotal`) is
      part of it too, and so is the trace on successful return: the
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
      allocation) also needs every reachable foreign contract to report
      every such otherwise unobserved allocation or to rule it out, and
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
      cannot establish from the occurrence list (it prunes only those
      whose presumed file and occurrence agree), or refuses the unit; it
      never drops one by `loc.file` alone. The rule applies to occurrence-bearing
      inputs (a frozen unit, or the pinned-environment driver mode):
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
      consumers need anyway. The first-exit forms take
      the source configuration `cfg` as an input, fixed at first to the
      default (default visibility, no attribute overrides) until this
      milestone's link interop makes visibility an input of `srcOf` and
      source startup; consumers refuse other configurations until then.
      Startup needs nothing new here: the source `C.StartupOK` statement
      is already in `VerifiedCCSpec`, and consumers at the `clang` level
      prove it for their units. Exit: `C.CallInTotal`,
      `C.CImplements` and these forms in `VerifiedCCSpec`, and `c_exec` proving a
      scalar loop with a non-vacuity theorem, with the standard axioms
      only and the independent-kernel check.

      Undefined behaviour is a proof obligation of this part, not
      something the semantics leaves stuck. In the C semantics it is an
      explicit outcome: a step to the state `wrong`
      (`VerifiedCCSpec/C/Step.lean`, `State.wrong`), which the LTS reports
      as `ub` and a behaviour as `Beh.ub` (`VerifiedCCSpec/Sem/Behaviour.lean`),
      distinct from a stuck state (`LTS.Stuck` excludes `ub`). The
      refinement theorem applies to unsafe sources too: `Beh.Improves`
      permits any target behaviour that extends a trace prefix at which
      the source reaches `Beh.ub`, so deviations justified by the source
      start only after undefined behaviour, and after it any continuation
      is permitted (`SafeAt` also admits continuations after an
      environment contract violation and witnessed stack-exhaustion
      faults after a matching prefix, which are not source UB).
      The safe-program corollary is the one that needs a no-UB proof:
      `SafeAt` takes `Sem.Safe`, that no source execution reaches `ub`, as
      a premise (`VerifiedCCSpec/Correctness.lean`), and so does `toImage`. So `C.CallInTotal`, and with it
      `C.CImplements`, states that no execution of an admitted call
      reaches undefined behaviour, which the user's proof establishes.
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
      onto the live shared blocks. The view is keyed by address, not by
      source block identifiers, so it is invariant under renaming
      blocks: a contract cannot tell whether an earlier private
      allocation was removed, which keeps the compiler's freedom to
      remove allocations. Pointer arguments (`List Val`) also carry block
      identifiers, as do pointer fragments in the bytes of a by-value
      `struct` or `union` argument (`Val.agg`), so they are normalised
      the same way, fragments included, but without
      losing provenance: a pointer is presented as its address together
      with the base address, extent and writability (the block's
      permission, so that `memset`'s precondition can tell a writable
      buffer from a read-only object with the same bytes), allocation kind
      and allocator identity (origin evidence that `EnvOp.alloc`, which
      today carries only address and size and also announces writable
      static storage, does not supply: an origin on the announcing
      operation, preserved through boundary matching, is a prerequisite of
      the allocator-aware contracts; so `free`'s precondition and downstream
      `AllocView` can tell a `malloc` block from a writable static object
      of the same layout, without block identifiers) of each live
      shared block its provenance may designate: none, one, or, for an unresolved pointer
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
      semantics leaves it indeterminate, since static initialisation
      zeroes it and an aggregate store can give it a readable value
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
      private memory. Inline assembly's `AsmContract.pre` is unchanged.
      Today `pre` is checked before `ToAbi` and `ExposeClosure` share an
      external call's argument blocks. With the shared-only view, `pre`
      and `allowed` see memory after that exposure, in both the
      successful-call rule and the UB rule, so that a local buffer
      passed to `strlen` is visible to its contract on the first call.
      Exposure chooses placements, and `pre` can now reject some and
      accept others (a contract requiring a 16-byte-aligned address for
      a local with 4-byte alignment), so contract UB is checked for each
      chosen placement, keeping the non-angelic placement rule
      (`docs/C-SEMANTICS.md`), not only by the absence of a call step. Each check of a proposed response
      (`allowed`, `topLevel`) sees the memory immediately before that
      response, so it includes environment steps that wrote or freed
      memory after control passed to the environment (a decrement
      contract judging a free on `extRet` sees the count after the
      decrement); a `callIn`'s admission check is separate, and sees the
      post-operation view described below (the event's memory operations
      applied), never used to validate a pre-response obligation. A
      contract also sees the shared view when control passed to the
      environment, kept for each pending call and, with nothing pending,
      the view at the last transfer of control to the environment at the
      top level (startup or the last `retOut`), kept across the top-level
      `envStep`s FOLLOWUP-7 adds, since a later `envStep`
      can overwrite a byte the response depends on (the entry-memory
      promise of *Environment contracts*), so it receives both views.
      These are source-side, state-level checks: the pre-response view is
      the source state before the response step, and masks and type
      information stay there; a `callIn`'s admission check (its
      arguments, and what the event's memory operations allocate and
      initialise for it) sees the post-operation view, the source state
      after the event's memory operations, which AbiMatch relates to the
      machine memory after those operations, separately from the
      pre-response view. On the target side AbiMatch's matching
      relation supplies the corresponding machine memory before each
      response, `extRet` included (whose event carries memory after its
      operations), so target events stay machine facts. A `docs/C-SEMANTICS.md` change, re-proved through every
      IR. Exit: contracts whose responses
      read memory (`strlen`, a decrement that frees at zero) and a
      top-level contract that requires a valid object behind an argument,
      each tested in C, `Lc` and `Cfg`. A top-level contract can inspect
      only announced blocks, and the semantics today rejects read-only
      environment allocations and allocations inside the image footprint
      (`docs/C-SEMANTICS.md`), so announcing a compacted read-only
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
      covers only the uses its intake accepts (constant sizes up to 4096
      bytes, result discarded); other copies of pointers or padding,
      such as variable-length ones, have no path and wait for that
      follow-up.
      Exit: a glibc library (`malloc`, `calloc`, `free`, `memcpy`,
      `memset`, `strlen`, `puts`, `exit`) checked against the pinned
      headers (`<stdlib.h>`, `<string.h>` and `<stdio.h>` with their
      transitive closure, in the one shared pinned header tree of the
      EmitC fixtures' prerequisite below, published before this exit), and `SafeStatement` applied to a hello world under it,
      with a witness that hello world emits the expected bytes and
      terminates with no contract violation (safety alone holds even if
      `puts`' contract rejects every response, since the run then ends
      in `envBad`).
    - **Function specifications.** In `VerifiedCCSpec`: `C.CallInTotal`,
      total correctness of one call into the units from the environment:
      no undefined behaviour, no stuck state, no divergence, and either
      a matching `retOut` or a process end (`exit`, `abort`, or a
      modelled trap, `Beh.trap`, from `__builtin_trap()` or a
      contract-permitted assembly trap) that the specification permits,
      which `toImage` preserves (a specification that permits no trap
      makes covered calls prove traps unreachable), with contract violations excused. Its
      safety part holds with no progress premise: no finite prefix of
      the call reaches undefined behaviour, including a prefix that ends
      inside a callback that never returns or after the environment
      idles (`envIdle`, which the source admits even when a contract
      forbids divergence), since `toImage` uses it to discharge
      `compile_safe`'s premise for every source execution. Its totality
      part's premise is that the environment makes progress on the work it
      controls: between control passing to it and its next event that
      returns control or ends the process, it takes finitely many steps;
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
      end provided every callback returns. The premise asks nothing of a
      callback that does not return: that is divergence of compiled
      code. Without the bound, a pending operation could call back
      forever, each turn finite, and never return. Time spent in callbacks into the units does not count as the
      environment's, so a callback that loops is divergence of compiled
      code, which the statement rules out. `CImplements units E sym spec`
      is for an environment `E` and a relation on arguments, result and
      shared memory before and after. `ImageGuarantee` is what this
      means for the loaded image. It covers every call to `sym` reached
      from a matching startup (`ImageStart`) through a prefix with no
      contract violation by the environment, where the call's entry
      state is related to the source call's by the boundary relation
      (AbiMatch). It takes the link premises that `SafeStatement` takes:
      - `LinkedFrom`, which the standalone image check establishes
        against the unit records;
      - footprint coverage: the loaded footprint, the runtime stack and
        relocated addresses included, lies in `E.imageArea`. A file check
        cannot establish this for an arbitrary `E`, so it stays an
        explicit premise, discharged by constructing `E.imageArea` from
        the loaded layout and proving coverage separately;
      - the source link's well-formedness (`C.Linked.WF`), which the
        compiler checks on the units;
      - `Open.LinkLoaded`, the loader assumption, which stays trusted.

      These tie the image's instructions to the units that `CImplements`
      is about. Its safety premise is the one `compile_safe` needs: every
      source execution from every matching start is free of undefined
      behaviour. That has two parts:
      - startup: `StartupOK` for every matching startup, since a static
        initialiser with undefined behaviour makes startup itself go
        wrong before any call. It is proved on its own, for example by
        evaluation on the units' initialisers;
      - calls: when `E` admits a call only to a symbol with a
        `CImplements` proof, and only with arguments and a shared entry
        state that satisfy that proof's precondition, and with the scalar
        admission condition (a legal placement for every parameter after
        the event's operations and decoding) at every reachable top-level
        and nested entry, `toImage` derives the premise for calls from
        those proofs; machine-stack headroom is a separate condition. `E` admits a call in two
        ways: through `EnvSpec.topLevel` with no external call pending,
        and, as a callback while something is pending, through every
        `ContractOK` path: a pending external call's `Contract.allowed`,
        and a pending inline-assembly block that may touch memory (the
        same `asmMemory` predicate, so nonempty basic `asm` is included),
        whose `AsmContract` admits callbacks through `asmRespOK`
        (`docs/C-SEMANTICS.md`). All are covered: the premise is that
        every contract, `AsmContract` included, that permits a callback
        into a proved symbol requires that proof's precondition, and that
        none permits a callback into an unproved one. `AsmContract.allowed`
        sees operands, history and the proposed event, not memory, so the
        memory-aware change extends it with the same shared view, and a
        callback's admission is checked after the memory operations it
        carries, by one gate common to external calls and assembly
        blocks. Each proof must therefore cover
        every entry that `E` admits, top-level or nested. Each proof covers the call
        from the waiting state, including parameter binding, since an
        admitted call with decodable arguments can still go wrong
        (`callInUB`) before its body starts. For such a call, under the same
      environment-progress premise, the image does one of four things:
      - returns as specified;
      - ends the process as the specification permits;
      - ends in a witnessed stack-exhaustion fault (*Finite stack*). A
        stack-bound certificate discharges it only together with an
        entry headroom premise: a foreign caller may enter at any
        ABI-aligned stack pointer whose return slot fits
        (`docs/TARGET-SEMANTICS.md`), so the premise bounds the headroom
        at entry and accounts for foreign stack use before any nested
        callback;
      - meets a contract violation by the environment during the call
        (`envBad`). That ends the guarantee, not necessarily the
        execution: nothing more is promised about it.

      `toImage` is sequential. Threaded calls need a concurrent per-call
      corollary, which milestone 10's whole-program concurrency theorem
      does not supply; it is a separate producer deliverable (requested
      by `verified_extern` and `lean-ffi-proofs`), outside this
      milestone. `toImage` has an invariant-relative form too, for
      proofs by `CImplementsFrom`: from `StartupEstablishes` and every
      admitted entry's preservation of the common `Inv` (top-level and
      nested entries alike), and from either the environment's
      unreachability of the storage `Inv` depends on (no address of it
      escapes) or a proof that every environment transition between
      entries preserves or re-establishes `Inv` (the top-level
      `envStep` turns after a call returns, FOLLOWUP-7's included, the
      pending-call steps before a callback, and the memory operations
      each `callIn` and callback entry carries), it derives the call-safety premise and the
      image guarantee, so a function whose safety depends on a private
      divisor set by an earlier call keeps its proof at the image. In
      `Main`: `CImplements.toImage`, proved from
      `compile_safe` and `compile_refines` together with a call-local
      refinement theorem, a new obligation of this milestone (#240):
      `compile_safe` and `compile_refines` match whole-image behaviours
      from startup, not continuations from a particular call-entry pair,
      and two executions can share an ABI prefix and entry snapshot while
      differing in private state. The call-local theorem says that from
      every entry pair that the boundary relation relates and that a
      continuation invariant relates, the image's continuation refines
      the source's continuation from that entry. The boundary relation
      covers the ABI prefix and the shared snapshot only; the
      continuation invariant relates private state (statics) and pending
      frames, which an earlier call can leave different behind identical
      ABI events. It is established at every covered entry from
      `ImageStart`, by the whole-image simulation up to that entry, not
      assumed from AbiMatch alone. The theorem
      also carries the environment-progress premise to the source
      side. A user's proof about the
      frozen AST then holds of the image without trusting the frontend's
      elaboration or the compiler. The C semantics stays trusted as the
      meaning of the AST, and a claim about the C source text still needs
      the source-to-AST correspondence, that is, the frontend (*Trusted
      base*). In a new library `VerifiedCCLogic`, importing
      `VerifiedCCSpec` only: function specifications for internal
      functions, reused across units when the body and its resolved
      dependencies are equal: the functions and objects it refers to,
      with their types, the composite types and layouts its type
      references resolve to in the unit, and the contracts and callee
      specifications its proof assumes (a wrapper proved to return zero
      under one `EnvSpec` need not under another). Otherwise the proof is
      over those dependencies as parameters;
      and `c_exec`, a
      symbolic executor with loop invariants. `C.CallInTotal`,
      `C.CImplements` and `c_exec` are the first exit (above). Exit, after
      the first: with `c_exec`, a read of environment memory under a
      memory-aware top-level contract, with a non-vacuity theorem; and
      `toImage` with the standard axioms only and the independent-kernel
      check.
      On the image side too: one linked fixture that discharges
      `toImage`'s premises together (startup, footprint coverage and the
      boundary relation) for an admitted call in a loaded image and
      transfers a memory postcondition through a matching return,
      following the loaded-call witnesses of `docs/TRUST.md`
      (`cc_premises`, `cc_call_return`).
    - **Compiling a frozen AST.** A library entry and a `lean-cc` mode
      that compile a given `Ast.Program` through exactly
      `Driver.CUnit.compileProgram`, and return the object, its unit
      record for the image check and the AST's hash. The source path
      runs the intake (`frontendSlice`) before `compileProgram`, and the
      intake drops unused system-header definitions. So the frozen path
      runs the same intake, and the theorem's units are the post-intake
      units: a proof library states its theorems about
      `intake ast systemFiles`, which is exactly what `LinkedFrom` names.
      The intake is not a function of the AST alone: `Slice.prune` takes
      the preprocessor's classification of system headers
      (`systemFiles`). So the frozen artifact carries that set, keyed by
      occurrence as the frontend freezes it (logical path and inclusion
      index, since a path-only set cannot tell two inclusions of one
      header with different roles apart), and the complete role-tagged
      occurrence list the mixed-role rejection reads (a user occurrence
      that leaves no AST node is in neither the AST nor that set), with the AST, and intake, the
      unit record and replay use that same encoding, and the hash, the unit record and the
      proof identity cover both; the record also carries the
      post-intake digest, and the image check compares all of them with
      the proof's identity. `frontendSlice`'s checks are listed. Those
      that replay can perform on the AST and `systemFiles` are run by
      every AST-only entry and by replay. The others need source text,
      tokens or the preprocessor (GNU case ranges are refused from the
      preprocessed text because elaboration can erase an empty range).
      They protect the correspondence between source and AST, and for a
      frozen unit that correspondence is outside the theorem, which is
      about the AST itself: the frontend's elaboration is trusted there,
      as `lean-ffi-proofs` and `verified_extern` list it. So that both
      paths still apply the same checks to the same kept definitions,
      the frontend's pinned elaboration records in the frozen AST the
      source facts each such check needs (frontend milestone 16: that a
      GNU case range was written, a member's written alignment
      specifier, a designator list's written order, a folded remainder,
      and so on), and this repository runs every check itself, each at
      the same stage as the source path runs it: the pruning policy
      (`Slice.prune`) and the checks stay here, and the frontend only
      supplies facts. Each check runs where the source path runs it:
      the whole-unit checks (GNU case ranges, refused before elaboration,
      so the pinned-source path consumes `elaboratePinned`'s
      pre-elaboration facts on failure as well as on success: a range
      that also triggers an elaboration error, a duplicate case, keeps
      the `slice.case-range` rejection first, which replay on an
      existing frozen AST does not exercise;
      the constant-overflow check, which covers unused system-header
      definitions too) on the whole frozen unit before pruning, with
      their facts kept for every definition, and the others, such as the
      volatile-designator check, on the pruned unit; a check's scope is
      separate from its stage (the `for`-clause function-declaration
      check runs before pruning, and the written-member-alignment check
      runs after it but over the original syntax tree), so their facts
      are kept for every definition, and an unused system-header helper
      the source path rejects is rejected here too. A test checks
      rejection parity on an unused header definition. Pruning is keyed by the per-definition pruning
      origins the frozen AST carries (every contributing occurrence of a
      file, with its role: a tentative `static int x;` in a system
      header and in the primary source merge into one definition), not
      by the presumed `loc.file`, and a definition is pruned only when
      all its origins are system occurrences. The byte-identity exit
      below runs on programs that both paths accept. Every public entry
      point that takes a frozen AST, and the image check's replay, checks
      it with the frontend's `WellTyped` checker first, as the driver
      does after elaboration, and checks the pruned unit again, as the
      driver also does (the theorem and `LinkedFrom` name the post-intake
      unit), since `compileProgram` alone accepts ASTs that describe no
      valid C program. The unit record of
      a frozen AST names the AST by its hash and records the effective
      code-generation settings (code model, visibility, per-function and
      per-data sections and the optimisation level), and the unit tag:
      `compileProgram` takes a tag that determines internal symbols and
      placement anchors, which `-c` derives from the resolved physical
      path today (`docs/DRIVER.md`). Both pinned compile paths (frozen and
      pinned-environment `-c`) derive it from the logical root and path
      instead, so a frozen artifact replays in another checkout. A
      logical root name alone is not link-wide unique (two separately
      frozen packages can each use `project` and `src/ffi.c`), and nor is
      a package name, so the tag also includes a replayable namespace
      unique among the linked inputs (the package name with its
      manifest's digest), duplicates are a link error naming both, and a
      test links two separately compiled units with the same package
      name, root name and relative path. The image check replays compilation from that AST,
      supplied with its hash, never by re-elaborating source. The checker
      recomputes the digest from a versioned encoding of the exact AST it
      replays, and compares it with the unit record and with the identity
      the proof names. Digest equality is only a lookup: different ASTs
      could share a digest and give identical bytes, so the checker
      compares the canonical encodings of the replayed AST and its
      intake inputs with the proof's exactly. The effective settings are theorem inputs too
      (`-fvisibility=` changes `srcOf` and which symbols the environment
      can reach), so the proof names the unit's configuration as well as
      its AST, and the checker compares both with the replay inputs. A mismatch is rejected even when the image bytes
      match, since two ASTs can differ in an unused declaration and still
      give identical code. Exit: on
      the test corpus, its objects' code and data are byte-identical to
      `lean-cc -c` on the same source, and so are their relocations and
      meaningful symbol entries, since two calls to different externals
      can differ only in the relocation target (the unit records differ, since
      `-c` records the source path and working directory). Ordinary
      unpinned `lean-cc -c` preprocesses (with the frontend's built-in
      preprocessor, `docs/TOOLCHAIN.md`; the host GCC serves only the
      host probes and the `-E -M` scan) against host paths, with no Env
      manifest, while a frozen AST comes from the frontend's built-in
      preprocessor under a pinned environment with logical root names
      (`lean-c-frontend` milestone 16). So the comparison side is
      `lean-cc -c` in a pinned-environment mode that preprocesses with
      the frontend's built-in preprocessor and the same Env manifest,
      giving the same inputs and logical paths. That mode builds on the
      driver's built-in-preprocessor path (#215) and on the frontend's
      `elaboratePinned`, a prerequisite of this slice; it is not compared
      against ordinary unpinned compilation. In that mode the pinned
      frontend's reads are authoritative for every read of C input: the
      overwrite checks and the dependency output (`-M`, `-MD`) use them,
      not the host `gcc -E -M` scan, and options that still need host
      preprocessing (`-save-temps`, `-H`, `-E` through the host) are
      refused, so no flag can select a different translation unit. An object it makes is still a
      source-record object, and today's replay preprocesses unpinned, in
      the recorded directory against host paths (`docs/DRIVER.md`), which can
      change `__FILE__` or pick other headers. So its unit record names
      the preprocessing mode, the Env manifest's identity and the identity
      (digest) of the original expected record of source bytes, headers
      and lookups, with the primary source's logical identity, and replay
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
        link with three changes:
        - `-Wl,-z,now` is added, since the PIE check refuses lazy
          binding;
        - `-Wl,--emit-relocs` is added, since the image check reads the
          retained static relocation records (`docs/DRIVER.md`), which
          Lake's link does not keep;
        - section garbage collection is turned off, because the
          theorem's linking premise (`LinkedFrom`) places every modelled
          section of the compiler's output (code and data; `.eh_frame` is
          unwind metadata outside the theorem, decision 63, and `lld` may
          coalesce its records, so it needs no intact placement and the
          checker accounts for it separately, open for #247), and there is no discard-aware link
          model. Lake appends the toolchain's `--gc-sections` after the
          lakefile's arguments, so the wrapper removes it from the
          actual `lld` invocation, or puts `--no-gc-sections` last. The
          exit test checks that an unreferenced compiled section
          survives, and that `-ffunction-sections` and `-fdata-sections`
          really split sections (per-symbol emission and placement in the
          checked object model, which knows only the canonical section
          names today, are prerequisites), so accepting the flags as
          no-ops cannot pass it. A discard-aware model, with its refinement proof, is
          later work.

        `lld`'s default layout also puts the read-only `.eh_frame`
        before `.text`, but the link model's well-formedness
        (`Linked.wfErrors`) requires `.text`, `.rodata`, `.data` and
        `.bss` in that order. So this milestone generalises the link
        model, with its proof, to the section orders `lld` produces under
        the checked profile, and the Lake PIE exit depends on it.

        Source unit records, like frozen-AST ones, record the effective
        code-generation settings, which replay uses. Records in the
        output can be dropped, and `lld` chooses which archive members
        an `extern_lib` contributes. So the wrapper takes the link's
        actual input inventory, archive members included, from `lld`'s
        input-selection trace (`--trace`), and placement from the link map
        (`-Wl,-Map`). Both name a member as `archive(member-name)`, so
        an archive that contains `lean-cc` units and two members of one
        name is refused on fresh links and restores, as the
        driver-managed path already does (`docs/DRIVER.md`); a wholly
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
        includes the runtime's `PT_TLS` segment, so this needs the PIE
        reader to accept TLS from foreign code (milestone 9's TLS);
      - symbol visibility: `-fvisibility=hidden` and
        `visibility("default")` (`LEAN_EXPORT`), the ELF `st_other`
        bits, and a link-model rule that hidden symbols are not
        preemptible. The bundled `lld` turns an input `GLOBAL HIDDEN`
        definition into `LOCAL HIDDEN` in the output's `.symtab`; the
        reader filters local definitions and the checker requires a
        global anchor to stay global (`docs/design/LINKING.md`). So the
        reader and checker accept that localisation for a definition the
        unit record says is a hidden global, while the link model keeps
        its cross-unit C linkage. Hidden is about dynamic export, not
        same-image reachability: a foreign object linked into the same
        executable or shared object can still call a hidden definition,
        and another image handed a hidden function's address can call it
        too, as `CallInTarget` admits for escaped function addresses
        (`docs/C-SEMANTICS.md`). A `callIn` identifies only an address,
        not the caller's image, so entry stays address-based; the by-name
        restriction (no other image resolves a hidden symbol by name)
        lives in the checked link and load resolution. The source side changes too: `C.Linked.WF`, which
        refuses visibility attributes today, accepts them, with the same
        rules for interposition and for which symbols the environment
        can reach, so that annotated files stay under the theorem. Each
        unit's effective default visibility (from `-fvisibility=`) and
        its attribute overrides are inputs of both the source model
        (`srcOf` and source startup's shared symbols) and the target's
        interface rules, so the two sides agree about an unannotated
        definition compiled with `-fvisibility=hidden`;
      - shared objects (`-shared` with PIC), with dynamic symbol
        resolution in the link model. The standalone check must accept
        a Lake `.so`. Today's reader requires a program interpreter and
        `DF_1_PIE` for `ET_DYN`, and the checker falls back to executable
        startup as its boundary label. So this needs a shared-object
        reader and a checked dynamic-load model, with the RELRO
        follow-up (`docs/design/CODE-MODELS.md`), and checked dynamic
        exports: `ImageCheck.dynamicProblemsWith` rejects every `.dynsym`
        definition inside a compiled piece today, which neither the reader
        nor hidden-symbol localization lifts, so exporting a `lean-cc`
        entry from the `.so` is an explicit dependency of the PIC slice
        and of this exit. Milestone 6 already
        promises PIC shared libraries as checked images, and that design
        requires the RELRO model before or with PIC, so the baseline
        `.so` reader, the dynamic-load model and RELRO land in milestone
        6's PIC slice, prerequisites of both PIC's exit and this
        milestone's exits; PIC cannot close waiting on this milestone.
        This milestone adds only the Lake-specific integration and
        compatibility. The RELRO model is needed by the
        executable exit too: the default Lake executable link puts the
        Lean runtime's vtables in `.data.rel.ro`, inside `PT_GNU_RELRO`,
        even with eager binding and section GC disabled, and
        `ImageCheck.dynamicProblemsWith` rejects object symbols in those
        pages even in foreign code. So modelled RELRO is a prerequisite
        of the checked PIE exit, together with the checker change that
        admits object symbols in modelled read-only RELRO pages and its
        permission proof (modelling the ranges alone does not lift that
        rejection);
      - unwind information: `.eh_frame` for every function, with and
        without `-g`, so that unwinders, `gdb` and `perf` pass through
        compiled frames. This becomes the default. Turning off both
        unwind-table modes (`-fno-unwind-tables
        -fno-asynchronous-unwind-tables`) still omits it. The unwind
        test needs `-g` to compile, which the driver refuses today,
        planned for milestone 11. So this milestone takes the part of
        that work that `-g` needs, line tables and CFI (*Debug
        information*), and leaves variable locations to milestone 11.
        The Meson default-build test (`tests/build-systems/run.sh`)
        requires both the `-g` and the `-fPIC` refusals today, and
        `docs/TESTING.md` documents that gate. Whichever of the two flags
        lands first, in this slice or in milestone 6, updates the test
        and `docs/TESTING.md` to require only the remaining refusal; the
        second drops the gate.
        CFI is metadata outside the theorem (decision
        63): `docs/TRUST.md` lists it as unverified, and an unwind test
        unwinds through every compiled frame of the test corpus, with
        and without `-g`;
      - callbacks: indirect calls to function pointers the environment
        supplies (lifting restriction 4). A foreign address has no
        function block or symbol, so it gains its identity, signature and
        contract through a registration that the contract library
        declares (for example a callback type with its contract), and
        that the environment's event announcing the pointer makes. This is
        designed with AbiMatch's callback case.

      The fixture's entry point is marked `visibility("default")`
      explicitly, or compiled with `-DLEAN_EXPORTING`: under
      `-fvisibility=hidden`, `LEAN_EXPORT` expands to nothing without
      that define, and a custom object job does not inherit it.

      Ordinary unpinned `lean-cc -c` already preprocesses with the
      frontend's built-in preprocessor, which does not go through the
      replay's recorded-directory wrapper (`docs/DRIVER.md`, *The working
      directory of the replay*), so a unit compiled with relative paths
      could fail replay from another directory: #215 (built-in
      preprocessing with the replay run in the recorded directory) is a
      prerequisite of this exit too, not only of the pinned mode.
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
      restores (a `[from verified_extern]` request). A module library's
      `lvcc` references can need load-time providers (earlier libraries
      in an importer's load order, not link inputs); making the
      importer gate's resolution of the actual ordered load scope
      evidence for the theorem's linking premise is a further `[from
      verified_extern]` request (its milestone 8), outside this
      milestone's exit, which keeps such references out of the `lvcc`
      check until it lands. This repository
      ships a generic audit hook for those modes; the clang-level audit
      itself is `verified_extern`'s (its milestone 1), a prerequisite
      of the modes' end-to-end tests only, so neither this milestone
      nor the clang guarantee waits for the image work. Lake can also restore an artifact from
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
      nor its IR call type is known. AbiMatch removes `Open.extOf` and
      the target's signature inventory (`docs/design/ABI-MATCH.md`): the
      image check inventories foreign functions by name (`Iface.extNames`,
      from the source declarations), and call types come from the source.
      So the foreign signature comes from a checked source and enters on
      the source side: the checked prototype completes the declaration
      the unit already has, which gives the call's C and IR call types,
      and the name stays in `Iface.extNames`, so the image check needs
      no signature. The pinned `lean.h` does not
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
      `lean_string_object`), even for a one-line `IO.println`, which the
      frontend rejects today (`unsupported.flexible-init`). Static
      flexible-array initialisers are a prerequisite too: their
      elaboration in the frontend (a `[from lean-verified-c-compiler]`
      request), object sizing, and verified lowering here. Exit: the emitted C of a pinned small Lean
      package compiles with `lean-cc` this way, the link inventory shows a
      `lean-cc` unit record for every emitted-C object, and the package's
      tests pass. Milestone 12's bootstrap test is the
      large form.
    - **Prerequisites** (of the exits after the first; the first exit
      needs none of them):
      - the lvcc CFrontend repin PR (to be opened): #253 (merged) moved this
        repository to v4.38.0-rc1 but kept its `CFrontend` pin at
        `82abe900`, and Lake loads one revision of a package, so a
        separate PR moves the pin to the published frontend `main`
        (`521a0a90`), for its own sake, not gated on frontend milestone 16's
        remaining deliverables. It is the separate TRUSTED PR #253's
        `docs/TOOLCHAIN.md` names: it adopts `lean-verified-asm` `main`
        together with the frontend's, ending #253's temporary
        `lean-verified-asm` compatibility branch. Kraken stays on
        `integration` (the commit asm `main` pins) until a compatible
        revision off it exists, upstream `main` with the toolchain and the
        consumers' changes or a published `kim-em/kraken` release branch;
        moving Kraken is a separate, later PR, under the dependency
        exception `docs/TOOLCHAIN.md` records, not a prerequisite of the
        repin. When kim-em/lean-c-frontend#200's deliverables land, a
        later repin to the frontend commit that completes milestone 16
        follows, which the exits that consume them need. It also migrates
        this repository to the frontend's renamed `LeanCFrontend`
        package, modules and AST namespace (kim-em/lean-c-frontend#221:
        a milestone 16 frozen AST has type `LeanCFrontend.Ast.Program`),
        and its acceptance includes the same resolved `hardwarefloat`
        revision as the frontend revision it consumes; the exits that
        consume frontend 16 interfaces (frozen-AST compilation, pinned
        replay) and the consumers' workspaces need it;
      - stack-argument lowering, incoming and outgoing, with `Bounds`'
        six-argument limit lifted (`docs/design/ABI-MATCH.md` leaves
        both in place), for the bootstrap: the generated
        `Driver/CheckImage.c` defines `Driver_CheckImage_checkPath`
        with seven pointer parameters;
      - `void *` values in parameters, locals and results, for the
        EmitC fixtures, small ones included (`lean_alloc_small_object`
        keeps `mi_malloc`'s `void *` result in a local, reached through
        `lean_io_result_mk_ok`), and for inih (milestone 5); the
        object-pointer casts below do not cover them;
      - object-pointer cast intake and lowering for the EmitC fixtures,
        small ones included: a module initializer calls
        `lean_io_result_mk_ok`, which reaches `lean_to_ctor`'s
        `lean_object *` to `lean_ctor_object *` cast, which
        `Slice.checkConv` refuses (neither tagged conversions nor
        function-pointer erasure cover it);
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
      - milestone 6 (PIE, then PIC, with the shared-object reader, the
        dynamic-load model and the modelled RELRO pages):
        Lake links PIE and compiles C with `-fPIC` (#150, #169, #187);
      - #36 (restriction 10), lifted with AbiMatch's memory snapshots
        at boundary events (decision 61), with no separate statement
        conjunct. The memory at `retOut` is part of the matched events,
        which gives `toImage` its facts about memory after a return. The
        snapshot alone does not cover what the environment does after
        the last top-level return. Lifting restriction 10 in full also
        needs top-level environment steps under `EnvSpec.topLevel`
        (FOLLOWUP-7) in every IR and the target, with their refinement
        proof; the C-level step and its lifetime update (retiring a block
        Lean frees between calls, so a reused address is a new block) come
        first, as a prerequisite of the downstream borrowed-binding exits,
        separately from transporting the step through the IRs and target;
      - for the milestone 12 bootstrap on rc1, a pinned wide-integer
        choice: `Init.Data.Nat.Big`'s emitted C calls `lean_uint64_mul_hi`
        and `lean_uint64_div_wide`, which the pinned `lean.h` implements
        with `__uint128_t` when `__SIZEOF_INT128__` is defined, and the
        intake refuses 128-bit integers, so either verified 128-bit
        support or a pinned bootstrap profile that leaves the macro
        undefined and selects the header's 64-bit fallbacks, exercised on
        the generated `BigNat` code;
      - milestone 9's atomics, for C that includes `<stdatomic.h>`, and
        its TLS, for the runtime's `PT_TLS` in Lake's default link;
        atomic structure members' C-level semantics and intake, earlier,
        for `lean-ffi-proofs` milestone 2's `lean.h` smoke test, which
        retains `lean_thunk_get` (it reads the atomic `m_value` member,
        and calls `lean_to_thunk`, whose `lean_object *` to
        `lean_thunk_object *` cast also needs source admission there,
        ahead of its lowering below), a `clang` gate; for the milestone 12 bootstrap on rc1 also their
        initialisation and lowering (`lean_once_cell_t`
        globals initialised with `LEAN_ONCE_CELL_INITIALIZER` have two
        `_Atomic(int)` members, which `Slice.memberOk` and
        `Slice.linkFree` reject);
      - milestone 9's inline-assembly lowering with AbiMatch cases for
        assembly entry, steps and return, before `toImage` covers
        callbacks from a pending assembly block; until then the image
        corollary rejects bound units with such blocks;
      - intake and verified lowering of tagged scalar pointer–integer
        conversions (`lean_box`, `lean_unbox`, `lean_is_scalar` in
        `lean.h`; even a minimal EmitC module initialiser calls
        `lean_box(0)`, and `Slice.checkConv` rejects both directions),
        for the small emitted-C fixture and the milestone 12 bootstrap,
        and of `LEAN_SCALAR_PTR_LITERAL` payload words in static
        constructor objects (arbitrary scalar bytes in pointer slots,
        untagged ones included, as in `Driver.ToolArgs.cppTable`'s
        `LEAN_SCALAR_PTR_LITERAL(2, 1, 1, 0, 0, 0, 0, 0)`, which
        `Slice.checkStaticInit` refuses today) for the bootstrap;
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
        with the unmodified emitted `main`, for EmitC's output (*Lean's
        emitted C*), and the modelled RELRO pages, for the Lake PIE link;
      - `noreturn` declarations in the intake: `lean.h` declares the
        `lean_internal_panic*` functions `LEAN_NORETURN`
        (`__attribute__((noreturn))`), and `Slice.checkFunction` refuses
        `f.noreturn` even on a declaration without a body, so including
        the unmodified header fails. The semantics already makes a return
        from such a function undefined (`Step.extRetNoreturnUB` for an
        environment one); this slice accepts noreturn declarations and
        calls through every IR with their proofs, tested against the
        unmodified pinned `lean.h`;
      - the EmitC fixtures' header search profile, pinned, with the
        system role for `lean.h`'s root (rc1 `leanc --print-cflags`
        passes it with `-I`, and `lean.h` does not mark itself), so
        pruning removes unused helpers such as `lean_float_array_uget`
        and the small fixture does not wait for `double *` support; if it uses
        rc1 `leanc`'s bundled `include/clang` root, that needs
        kim-em/lean-c-frontend#213 (`cpp.if-syntax` failures there) and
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
        unpinned `lean-cc -c` has no Env manifest, so it cannot select a
        frontend virtual header, so these builds use the
        pinned-environment built-in-preprocessor mode (#215 and the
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
      - #244 (lld, image check) and milestone 9's TLS: `.tbss` shares a
        virtual address with `.init_array` in the Lake PIE, and
        `Elf.File.sectionOverlapErrors` rejects it; `.tbss`'s zero-fill
        must not count as loaded storage while real overlaps stay
        rejected, and file-backed `.tdata` bytes (at the start of a
        `PT_LOAD` in a link against the pinned runtime) stay in the
        overlap check;
      - #243 (driver as Lake's compiler): `__has_include` probes of a
        header that is never included change the compiled branch but not
        `-M`'s list, so the object trace needs the probe results (or the
        preprocessed input), with a probe-only header test;
      - #243: the custom-target fixture has no `lean_exe`, so `lake exe`
        reports an unknown executable; the docs name the checked script
        as its launch command and scope the unchecked-`lake exe` warning
        to packages that use `lean_exe`;
      - #245 (visibility): a test of a foreign object calling a hidden
        `lean-cc` function in the same image; and the inih harness
        assertion, which today accepts a build or any clean refusal:
        until visibility lands it requires the refusal naming
        `-fvisibility=hidden` (milestone 5's exit), then the intake's
        refusal of the function-pointer parameters until function-pointer
        intake and indirect-call lowering land, then the refusal of
        `(ini_reader)fgets` until that cast's lowering lands, then the
        `slice.string` refusal of `ini.c`'s literals until string-literal
        intake and lowering land, then the `void *` refusal until `void *`
        values land, then the uninitialised-aggregate refusal until that
        slice lands, then the `slice.init` refusal of the `""` array
        initialisers until that step lands (the gate selects the expected
        refusal from the prerequisites still missing; the object-pointer
        conversion refusal is among them), and only
        once all eight have landed a successful build that passes the project's own tests, as
        Testing item 3 requires (this milestone's); a runner that tests
        the `lean-cc` build against untouched pinned baselines (inih's own
        script calls `gcc` and rewrites them; round 23);
      - #249: the provisioned glibc tree sits behind the frontend's
        `math.h` overlay (which wraps glibc through `#include_next`), in
        the same search order on replay, so `isnan` keeps the overlay's
        definition;
      - #242 (round 21): the folded-remainder and static `_Bool`
        initialiser checks join the pre-pruning group, covered by the
        rejection-parity test;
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
      call-local refinement theorem this milestone does require for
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
