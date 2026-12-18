# Status of lean-verified-c-compiler

As of 2026-12-18 19:40 AEDT, main at `7f0fbab03`.

Toolchain `leanprover/lean4:v4.38.0-rc1` (`docs/TOOLCHAIN.md`). Pins
(`lake-manifest.json`): lean-c-frontend `521a0a90` (Lake package
`LeanCFrontend`), lean-verified-asm `d905d0e3`, Kraken `35c1bf14`,
hardwarefloat `030807f8`. The open PR #526 moves lean-c-frontend to
`f8a2f9da`.

## Milestones

The milestones are those of PLAN.md, *Milestones*. The dates are
estimates, from the pace on main: 2 commits on 2026-12-12, 10 on
12-13, 8 on 12-14, 19 on 12-15, 34 on 12-16, 107 on 12-17 and 54 so
far on 12-18 (AEDT), with many merges a day landing in parallel. They
assume that pace holds, and they move with the maintainer's reviews
where a milestone waits on one.

| # | Milestone | State | Estimate |
|---|---|---|---|
| 1 | Skeleton and boundaries | done | |
| 2 | The memory-bridge spike | done | |
| 3 | First slice | done | |
| 4 | Language slices | in progress (decision 50: C2a and C2b merged; C2c in progress) | 2026-12-20 to 12-24 |
| 5 | Driver for real builds | in progress | 2026-12-21 to 12-27 |
| 6 | Code-model slices (PIE, then PIC) | in progress (PIE done; PIC PRs 2, 3, 4a and 6a merged; PR 4b in review) | 2026-12-20 to 12-24 |
| 7 | SSA and the proved allocator | done | |
| 8 | Optimisation slices | in progress (design merged; PR 1a in review) | 2027-01-05 to 01-31 |
| 9 | Further language slices | in progress (semantics) | 2026-12-24 to 2027-01-10 |
| 10 | Concurrency | in progress (design: part A merged; part B in review) | 2027-01-10 to 02-15 |
| 11 | Hardening and debug information | not started | 2027-01-10 to 01-31 |
| 12 | Real code at scale | not started | 2027-02-01 to 03-15 |
| 13 | AArch64 | not started | 2027-02-15 to 04-15 |

No estimate moved: the merges since the last snapshot close items
inside milestones 4, 5, 6 and 10, but each milestone's long pole is
unchanged.

The main items left in each milestone that is not done, and what it
waits on. The full lists are in the design notes named, and the C
semantics' own gaps and restrictions are in `docs/C-SEMANTICS.md`.

- **4.** The intake has the integer types other than `__int128`,
  `unsigned __int128` and enumerated types; `_Bool`; `const` and
  `restrict`; structure layout and member access; the control flow of
  the first slice plus `do`, `for`, `switch` and `goto`; some
  builtins; `void *` with pointer conversions; arrays initialised from
  string literals (#226); and the decision-72 refusals (*Available*,
  below). The C semantics of most of the rest is on main, ahead of the
  compiler. Decision 50: C1 (#284), C2a (#485) and C2b (#484) are
  merged; C2c, the switch of the main statements to `RefinesBy`, is
  being implemented on the branch `d50-c2c-switch`, with no PR yet.
  Left, in the semantics, the compiler and the intake: enumerated
  objects (open issue #416: no access in the semantics), the 128-bit
  types, the `_Bool` follow-ups (open issue #54), structures and
  unions as values and under the ABI (after C2c), bit-fields, floats
  (`docs/design/FLOATS.md`), string literals as expressions, varargs
  (with the decision-72 constraint of open issue #489 on the `va_list`
  design), `volatile`, and the other builtins, the object-size
  builtins among them. Some combinations stay refused after their
  slice opens, for example a volatile structure's member
  initialisation (open issue #289). Waits on nothing outside this
  repository.
- **5.** The Autoconf, CMake and Meson toy projects build and pass
  their own tests, with two workarounds, and the build-system harness
  passes (*Available*, below). `lean-cc` can be Lake's C compiler for
  a package's C files (`docs/DRIVER.md`, *Lean's Lake*), takes `-fpic`
  and `-fPIC` on the compile side (#470), and refuses the placement
  attributes the frontend drops (#330). Left: the rest of the driver
  flag set (`docs/DRIVER.md`; for example `-shared` waits on milestone
  6, `-g` on milestone 11, and `-O0` running no optional rule on
  milestone 8's PR 1a, #424); and the pinned real projects
  (`docs/TESTING.md`, *Build systems*). lean-cc refuses those with
  reasons: expat at configure, on Autoconf's C99 probe, which has a
  VLA (milestone 9); zlib at the intake (structures, initialisers,
  string literals); inih's build on `-fvisibility=hidden` (open issue
  #245, with #469 in review), and its `ini.c` under `-fsyntax-only` at
  the intake. Waits on string literals as expressions (milestone 4),
  VLAs (milestone 9) and hidden visibility.
- **6.** PIE is done. Of the PIC shared-library series of
  `docs/design/CODE-MODELS.md` section 10, PR 2 (`PT_GNU_RELRO`,
  #304), PR 3 (the code model in `Opts`, local aliases and the import
  call's lowering, #419), PR 4a (the reader and the check of a shared
  object, #472) and PR 6a (`-fpic` and `-fPIC` on the compile side,
  #470) are merged. In review: PR 4b, a shared object's relocations,
  protected slots and initialisers (#501). Left: PR 5, the library
  statement, which waits on the maintainer's review; and the rest of
  PR 6, the driver (`-shared`).
- **8.** The design is on main (#295, `docs/design/OPT.md`), with the
  first optional selection rules (#292). Next is PR 1, split as 1a,
  the optimisation level (#424, in review: `Opts.optLevel`, the
  optional rules off at `-O0`, selection per unit, the level in the
  unit and AST records, so also open issue #412), and 1b, constant
  folding. Then `OPT.md` section 8's two tracks of passes, each proved
  or with a proved validator and each measured, until the runtime,
  code-size and compile-time targets are met. The exit criterion is
  ruled (`OPT.md` section 9, question 1, option (a)): the milestone
  stays open, its PRs landing alongside milestones 4 and 9, and closes
  on the first passing protocol verdict that meets `OPT.md` section
  4.2. That needs every pinned workload built and measured under the
  protocol: after the rest of milestone 4 (strings, varargs),
  milestone 9's VLAs and atomics, a checked `-Wl,-E`, and, for the Lua
  workloads, computed `goto`. The frontend has it upstream
  (kim-em/lean-c-frontend#283, closing kim-em/lean-c-frontend#229);
  it needs the repin queued after #526, then a compiler slice here.
- **9.** The C semantics of VLAs and `alloca`, TLS, atomics under the
  sequential semantics, inline assembly and `float`/`double _Complex`
  is on main; the intake refuses all of them. Left: their compiler
  support and proofs, the stack-bound certificate for VLAs and
  `alloca`, and the exit tests (lean-c-frontend's programs; for
  complex, the differential and ABI tests). The TLS slice is the
  lowering; its two-thread exit tests move to milestone 10 (PLAN.md
  dated note, #499). Before each opens, its documented semantics and
  frontend gaps are fixed or refused; for complex, for example,
  compound assignment (open issue #288) and folded `__builtin_complex`
  sequencing (open issue #286). Waits on milestone 4's floats, varargs
  (the complex ABI test reads a complex argument through `va_arg`)
  and structures.
- **10.** Part A of the design note, the memory model and its
  mechanisms, is on main (#281, `docs/design/CONCURRENCY.md`). Part B
  is in review as #149, with the stdio stream model in the draft #430,
  after #149. Volatile and union atomics, mixed-size atomics and
  `pthread_*` calls in a unit are refused at intake (open issue #371
  tracks lifting the `pthread_*` refusal). The decision-72 blockers
  from the pinned glibc's runtime behaviour are gathered in open issue
  #477, with #482, #504 and #514 beside it, and #420 and #422 for
  stream calls. Left: the C11-fragment memory model, the x86-TSO
  lifting, and the concurrency theorem with its preservation by every
  optimisation. The new theorem statements wait on the maintainer's
  review. The source machine and the TSO lifting wait only on the
  design; the compiler's part waits also on milestone 9's sequential
  atomics in the compiler.
- **11.** Not started as a slice: the hardening options with their
  guarantees, `-g` (line information and CFI for unwinding), DWARF
  variable locations with their validator, and the reproducibility
  test. `-fstack-clash-protection` is accepted now under a dated
  exception (decision 62:b, `docs/TRUST.md`). `_FORTIFY_SOURCE` waits
  on the object-size builtins (milestone 4).
- **12.** Not started: musl with libc-test, Redis or curl, CPython,
  SQLite's Tcl suite and the generated-C bootstrap test, each built and
  tested through `lean-cc`. The software tracker (`docs/TRACKER.md`)
  attempts a corpus today, but it is not this milestone's suite. Waits
  on milestones 4, 5, 6 and 9 for coverage, on 10 for threaded
  projects, and, for the bootstrap, on GNU static flexible-array
  initialisers: the frontend has them upstream
  (kim-em/lean-c-frontend#214, closed), #526 brings them in and
  refuses them at the intake, and open issue #537 tracks their
  semantics.
- **13.** Not started: an AArch64 back end with AAPCS64 aggregates and
  varargs, relocations, FP/SIMD register preservation and an Arm
  floating-point environment. It is built on Kraken's AArch64 semantics
  and the companions' AArch64 instances.

Proposed, not yet in PLAN.md: milestone 14, C function specifications
and Lean-toolchain interop, in the open PR #236. Its image-check part
is designed on main (#293, `docs/design/IMAGE-CHECK.md`), with the
implementation's PR series in that note's section 9.

## Being worked on now

All of these are open PRs unless marked otherwise. Where a PR is
described in another section, it is only named here.

- Image check and #290 (*Issues*, below). PR 1, the memory at a
  return to the environment, is merged (#493).
  - #483: PR 5, the frozen-AST compile API (#242).
  - #495: PR 2a, #239's C-level statements (`CallInTotal`,
    `CImplements`, the environment-progress premise).
  - #496: PR 2a′, the semantics keeps `Mem.EnvClosed`, so
    `CImplements` asks only `CallInTotal`.
  - #519 (draft): PR 2a″, the callback and memory fixtures for
    `CallSpec`.
  - C2c, decision 50's switch to `RefinesBy`: being implemented on
    `d50-c2c-switch`, no PR yet.
  - #244: #467 (accounting for units a `--gc-sections` link
    discards), #488 (lld's `.relro_padding` left out of the loader's
    view) and #490 (`.text` and `.rodata` share a section rank for
    lld's layout; lld and Lake link fixtures), then a planned PR for
    foreign RELRO objects beside our pieces, not yet opened.
- Lake and visibility (milestone 14): #469 (#245, part a, visibility
  with GNU ld). #243 waits only on it.
- Frontend repin: #526, lean-c-frontend `f8a2f9da` (generated helper
  calls flagged, new builtin nodes refused, flexible-array initialisers
  refused, the codec fix for #480's item 1). It merges before #483.
  The next repin, for labels as values (kim-em/lean-c-frontend#283),
  is queued after it.
- PIC (milestone 6): #501 (PR 4b).
- Optimisation (milestone 8): #424 (PR 1a).
- Semantics, cross-cutting: #494 (#440's PR 2: same-object rules for
  distinct ambiguous pointers that share a candidate); #532 (the
  choice oracle's indeterminate-read fix, C1: a character read of a
  never-written byte picks it).
- Designs: #149 and #430 (milestone 10) and #236 (milestone 14).
- Tooling: #468 (`scripts/mutation_check.py`'s named-test ranges from
  Lean's `.ilean` files, closing #417 and #410).

## Issues of special interest to other sessions

Every issue here is open unless marked otherwise.

- **#290** (from a downstream verification project): the pieces its
  `lvcc-compile` and `lvcc` levels need, scheduled ahead of milestone
  order. Its scope comments of 2026-12-18 split it.
  - Done: item 1, `lvcc-compile` (#298, `docs/LVCC-COMPILE.md`); item
    2a, foreign `PT_TLS` in the image check (#296); PIE linking (#150,
    #169, #187); the design of the AST-only image check and
    `CImplements.toImage` (#293, `docs/design/IMAGE-CHECK.md`); and
    the series' PR 1 (#493).
  - What closes #290: item 2b, the Lake and lld side of open issue
    #244, in four PRs: #488, #467 and #490 in review, and the foreign
    RELRO PR, planned. Plain C links with lld are checked once the
    first three merge; a Lake executable with the Lean runtime needs
    the fourth.
  - Estimate: about 1 to 2 days, if the review rounds of #244's chain
    go as recent ones have.
  - The rest of the image-check series, at the same priority, is
    tracked on its own issues: PR 2, `C.CallInTotal`, `CImplements`
    and then `ImageGuarantee` (#239: #495, #496 and #519 above); PRs 3
    and 4, the call-local refinement and `CImplements.toImage` (#240,
    after C2c); PR 5, the frozen-AST compile API (#242, #483 in
    review); PR 6, the AST-only image check (#242, after PR 5); and
    PR 7, the loaded-call fixture (after PRs 4 and 6). PRs 2 to 4 and
    7 also need decision 50's C2c.
  - Open issue #412: milestone 8's PR 1 (#424) bumps the AST record to
    version 3 (version 2 is #473's edition in the profile), with the
    optimisation level in its proof identity, a breaking change for
    consumers. Open issues #347 and #328 have
    pre-existing items from #298's and #296's reviews; #522 and #524
    from #483's and #493's.
  - Open issue #480 has pre-existing defects found in #293's review:
    the lossy codec identity on the C-source path, `--check-image`
    reading the image twice, and note deduplication before the tag
    check. The codec item is fixed upstream (kim-em/lean-c-frontend#276
    and #228, both closed) and arrives with #526, which tests it.
- **#243**: lean-cc as Lake's C compiler (milestone 14). PR A is on
  main (#466), and `-fpic` and `-fPIC` on the compile side are on main
  (#470, PIC PR 6a). It waits only on #245.
- **#245**: symbol visibility (`-fvisibility=hidden`, `LEAN_EXPORT`;
  milestone 14). Part a is in review as #469, visibility with GNU ld,
  under a narrowed scope: default and hidden visibility are admitted,
  and `protected`, `internal` and the other cases outside it are
  refused. Open issue #479 has pre-existing findings from its review.
- **#244**: link compatibility with lld, and a standalone image check
  (under #290, above). Open issue #509 has pre-existing defects found
  by its PRs' reviews.
- **#36**, **#239**, **#240** and **#242**: the image-check series'
  issues (under #290, above). #36 stays open after its snapshot part
  (#493).
- **#309** (from a downstream verification project): closed. A failed
  placement at a call is now a resource fault: the design is on main
  (#312), and objects that fit alone are always placeable (#351). Open
  issue #313 tracks revealing an address with none left. #487's P1,
  call-in visibility, is fixed on main (#517); #481, #491 and #502 have
  the reviews' other pre-existing findings.
- **#422**: in the planned concurrency model (#149), the stream calls
  the pinned glibc completes without the stream lock (a zero-size
  `fread` or `fwrite`, `fgets` with `n` of 1, `ungetc(EOF, s)`,
  `perror` on its temporary-stream path) give no C17 7.21.2p8
  ordering edge: less defined than C17, under decision 72. Open issue
  #420 is its sibling, for the caller-object accesses of stream calls.
- **#261** (from a downstream verification project): publish milestone
  14's C-level part (`CImplements`, `CallInTotal`, `c_exec`) before
  `toImage`. Answered: the open PR #236 makes it milestone 14's first
  exit and closes the issue if it merges. The statements themselves
  are in review as #495.
- **#308** (from a downstream verification project): adopt GCC's
  documented reading of signed `<<` (`1 << 31`, `-1 << 1`). On main
  (#451): the C semantics takes GCC's two's-complement reading
  (`c17-137`), with the compiler unchanged; the issue is still open.
  In constant expressions lean-cc still refuses these shifts (open
  issue #450).
- **#269**: follow lean-c-frontend's `CFrontend` to `LeanCFrontend`
  rename. Done on main by #294; the issue is still open.
- **#215**: C input on lean-c-frontend's built-in preprocessor. On
  main, compiling C uses it (the pinned frontend's default), and the
  replay of a recorded unit runs in the record's directory. Left:
  protecting the preprocessor's real read set in the replay (open
  issue #315, P1), replay hardening (open issue #317), and what else
  the move needs (dependency scans, environment guards, prefix maps,
  `-save-temps`, dialect checks such as `#elifdef`), listed in the
  issue.
- **#26** and **#23** (from lean-c-frontend): compile its VLA and
  inline-assembly ASTs (milestone 9). The semantics is on main; the
  compiler support is not.
- **#248**: callbacks through function pointers from the environment
  (milestone 14). It also records what decision 50's C2 must restore
  after #284: until C2c, a call in at an address the environment
  cannot call (`CallInTarget` fails, such as a static function whose
  address it never saw) is an excused environment violation.
- Companion requests met on main but still open: **#2** and **#4**
  (the milestone-1 skeleton for the asm and frontend integration
  fixtures), **#5** (the shared SysV classifier's interface questions,
  answered), **#118** (lean-verified-asm's program type and printer,
  which the compiler emits through; no reply), **#46**
  (lean-hardware-float's milestone 19 renames, already in the pinned
  `030807f8`), **#25** (the asm package and module rename, in
  `lake-manifest.json`), and **#63** (the coordinated v4.37.0 bump,
  superseded: main is on v4.38.0-rc1).
- **#33** (from lean-hardware-float): its rename. The Lake dependency
  is `hardwarefloat`; PLAN.md's repository roster and dependency table
  still say `lean-x86-float`.
- **#34** (from lean-hardware-float): record the release-tag policy in
  PLAN.md or the README. As amended by the owner: no tags until the
  plan is essentially complete (its Definition of done met apart from
  items recorded as blocked upstream); from then on, a tag for every
  Lean stable release and release candidate. Not yet recorded here.
- Follow-up issues filed since the last snapshot, all open:
  - #514 and #504: decision-72 blockers (a byte copied from a live
    pointer loses its value when the pointee dies; a compare-exchange
    over unspecified or padding bytes).
  - #537: GCC's static flexible-array initialiser, its larger extent
    (refused at the intake by #526).
  - #536: semantic rules for the builtin nodes #526 brings in.
  - #528: a user header with `#pragma GCC system_header` followed by
    an include is classed as a system file, pruning its earlier
    definitions.
  - #518: a canonical no-target call-in payload, a follow-up from
    C2c (after #487).
  - #503: `Slice.prune` misses references kept only in a typed
    initialiser.
  - #506: two C17-undefined unsequenced cases not flagged.
  - #510: transition-level fixtures for #440's PR 2.
  - #498 and #513: follow-ups from #470's review, the second on
    `CODE-MODELS.md`.
  - #521, #522, #524 and #531: pre-existing defects found reviewing
    #511, #483, #493 and #526.
  - #520, #523, #527, #530, #533 and #534: pre-existing findings from
    #517's review rounds.
  - #505 and #515: documentation wording found in the reviews of
    #495 and #496, and of #493.
  - #497, #507, #508, #512, #516, #525, #529 and #535:
    `scripts/mutation_check.py` and the mutation suite.
- Closed since the last snapshot: **#309** (#351), **#465** (#486)
  and **#487** (#517).

## Available

What works on main:

- **`lean-cc`**, a GCC-compatible driver (`docs/DRIVER.md`): the GCC
  flag families accepted and recorded, or refused with the reason;
  dependency files, `-save-temps`, `-v`, `-###`, `-print-*`, response
  files, mixed inputs in link order, and the configure-time probes of
  Autoconf, CMake and Meson. C inside the intake is compiled through
  `Compile.compileUnit`: lean-c-frontend, the intake, lowering,
  linearisation, SSA construction, rule-based instruction selection,
  the proved register allocator, SSA destruction, and emission through
  lean-verified-asm. A program outside the intake is refused with the
  reasons the driver reaches (the intake check lists every reason it
  finds); nothing falls back to another compiler. `-ffunction-sections`
  and `-fdata-sections` are accepted as layout no-ops, and lean-cc can
  serve as Lake's C compiler (`docs/DRIVER.md`, *Lean's Lake*).
  `-fpic` and `-fPIC` are taken on the compile side (#470); the
  placement attributes the frontend drops are refused (#330); and
  `<threads.h>` is refused in C99 units, with the edition recorded in
  each unit's profile (#473, #500).
- **The intake** (`docs/design/SLICES.md`): the standard integer
  types (not `__int128`, `unsigned __int128` or enumerated types),
  `_Bool`, `const` and `restrict` on the slice's types (no `const`
  structure or union members), pointers, `void *` and the conversions
  between object pointer types (not arithmetic on `void *`),
  functions, globals, external calls including glibc functions such as
  `strlen`, `strcmp`, `puts`, `malloc`, `free` and `memset` (not yet
  `printf`, which needs varargs), `if`, `while`, `do`, `for`,
  `break`, `continue`, `switch`, labels and `goto`, structure and
  union objects with member access and pointers to them, arrays
  initialised from string literals (`char buf[] = "ok"`, #226); and the builtins `__builtin_bswap16/32/64`,
  `clz`, `ctz` and `popcount` (with their `l` and `ll` forms),
  `__builtin_unreachable`, `__builtin_trap`, the overflow-checking
  builtins, and `__builtin_memcpy` with an integer literal or `sizeof`
  size from 0 to 4096, pointer operands of slice types, and its value
  discarded (SLICES.md, *Builtins*). Under decision 72, the intake
  also refuses specific programs that the C semantics would make less
  defined than C17 (`docs/C-SEMANTICS.md`, *The decision-72
  refusals*, #279; the cases not yet kept out are listed there).
- **The main theorems**, proved and kernel-checked with only `propext`,
  `Classical.choice` and `Quot.sound` (`Main/Theorems.lean`):
  `compile_refines`, `compile_no_stuck`, `compile_safe` and
  `compile_total`, with their statements in
  `VerifiedCCSpec/Correctness.lean`. They cover the units the intake
  accepts, with separate compilation and foreign components, under the
  statements' premises: refinement and safety are about the loaded
  x86-64 Linux image in an environment that keeps its contract, and
  `compile_safe` assumes the source is safe; `compile_total` proves
  that accepted units compile and that the model's link (`Link.link`)
  of well-formed units, with admissible distinct tags, succeeds with
  any foreign components fit for them. `compile_total_wt` is totality
  for the frontend's well-typed units inside the slice. Proof hygiene
  (`docs/design/HYGIENE.md`): the axiom check, independent kernel
  checks and golden statement dependencies.
- **The linked-image check**, run on final executable links whose
  lean-cc units (compiled in the same invocation or carried by their
  unit records) have code or data: freestanding links (non-PIE) and
  links with the host C library (`-z now`), PIE or not (the host gcc's
  default, or `-pie`/`-no-pie`). Not checked, with a note or a refusal
  under `-fvcc-require-image-check`: a hosted `-static` link, a link
  whose effective linker flags ask for lazy binding, and a final link
  with no lean-cc unit or only declarations (`docs/TRUST.md`). A
  standalone `--check-image` given units with no code or data refuses
  (#452). A partial link (`-r`) makes an object, not an image: it is
  checked only when a later `lean-cc` final link of the kind above
  includes it and can replay its unit records. A final link by another
  driver is not checked. An image may carry another object's
  thread-local storage (one `PT_TLS`, as the Lean runtime brings);
  thread-local dynamic symbols are refused.
- **`lvcc-compile`** (`docs/LVCC-COMPILE.md`): `lean-cc -c` of one C
  file with `-fvcc-ast-record=` writes an AST record tying the object
  to its post-intake unit, and `--check-ast-record=` checks a record
  by replaying the pruning and the compile.
- **The C semantics** (`VerifiedCCSpec/C/`, `docs/C-SEMANTICS.md`) of
  the intake, plus, ahead of the compiler, most of what milestones 4
  and 9 add (structures and unions as values, bit-fields, floating
  point, varargs, volatile, the builtins, string literals, VLAs and
  `alloca`, TLS, atomics, inline assembly and complex types), with the
  gaps and restrictions that document lists. Signed `<<` follows GCC's
  two's-complement reading (#451). The open target semantics with the
  C events (`VerifiedCCSpec/Target/X64/Open.lean`,
  `docs/TARGET-SEMANTICS.md`).
- **Real builds**: an Autoconf, a CMake and a Meson project configure,
  build and pass their own tests with `CC=lean-cc`, and their programs
  pass the linked-image check at link time. Two defaults are worked
  around: Autoconf is configured as a cross build (its
  cross-compilation probe is refused for its string literals), and
  Meson runs with `-Db_staticpic=false -Ddebug=false` (`docs/TESTING.md`,
  *Build systems*). The harness, `tests/build-systems/run.sh`, passes,
  including the recheck from unit records alone (`--check-image`),
  given Autoconf 2.70 or later and meson on the PATH.
- **Testing**: differential testing against gcc `-O0`
  (`tests/difftest/`), ABI interop in all four lean-cc/gcc combinations
  (`tests/abi/`), the mutation checks of the trusted code
  (`docs/design/MUTATIONS.md`), and `tests/run.sh` with `--only` and
  `--list` (`docs/TESTING.md`), including a Lake area that builds,
  links and runs a Lake package with lean-cc.
- **The software tracker**, a GitHub Pages site (`docs/TRACKER.md`):
  what `lean-cc` compiles, with package rows and only-blocker display
  (#270), and what unblocks the rest. It runs after a successful CI
  run on main. Hosted CI on main passes again, and the tracker's
  latest completed run, on `3c3ef9544`, succeeded.
- **The benchmark protocol** (`docs/BENCHMARKS.md`, `bench/`) and its
  nightly runs on the pinned machine.

## Requests open upstream

Besides the frontend fix #286 tracks, nothing on main is blocked on
another repository. Several frontend fixes are upstream but after the
pinned `521a0a90`, so they need a repin. #526 (`f8a2f9da`) brings in
kim-em/lean-c-frontend#214 (GNU static flexible-array initialisers,
milestone 12's bootstrap), #237 (a host crash after a located error
under the external preprocessor adapter), #276 (the codec's widths)
and #228 (generated helper call sites). Labels as values
(kim-em/lean-c-frontend#283, for milestone 8's Lua workloads) need the
repin after it.

- kim-em/lean-verified-asm#14: a declarative specification of
  `Program.check`. The compiler proves the specification it needs
  itself (`VerifiedCC/Proof/Asm/CheckSpec.lean`), so this would only
  move that proof upstream.

## Notes for consumers

- `docs/PROFILE.md` is version 0, a proposal. Each entry names its owning
  repository; owners please confirm or correct through a `cross-repo`
  issue.
- lean-c-frontend is the Lake package `LeanCFrontend` at the current
  pin. lean-verified-asm is pinned by the URL
  `kim-em/lean-verified-asm`.
