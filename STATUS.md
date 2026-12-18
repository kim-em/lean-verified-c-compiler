# Status of lean-verified-c-compiler

As of 2026-12-18 11:40 AEDT, main at `d5dbbda8f`.

Toolchain `leanprover/lean4:v4.38.0-rc1` (`docs/TOOLCHAIN.md`). Pins
(`lake-manifest.json`): lean-c-frontend `521a0a90` (Lake package
`LeanCFrontend`), lean-verified-asm `d905d0e3`, Kraken `35c1bf14`,
hardwarefloat `030807f8`.

## Milestones

The milestones are those of PLAN.md, *Milestones*. The dates are
estimates, from the pace on main: 1 merged PR on 2026-12-12, 10 on
12-13, 8 on 12-14, 19 on 12-15, 34 on 12-16, 107 on 12-17 and 24 so
far on 12-18 (AEDT), with many merges a day landing in parallel. They
assume that pace holds, and they move with Kim's reviews where a
milestone waits on one.

| # | Milestone | State | Estimate |
|---|---|---|---|
| 1 | Skeleton and boundaries | done | |
| 2 | The memory-bridge spike | done | |
| 3 | First slice | done | |
| 4 | Language slices | in progress | 2026-12-20 to 12-24 |
| 5 | Driver for real builds | in progress | 2026-12-21 to 12-27 |
| 6 | Code-model slices (PIE, then PIC) | in progress (PIE done; PIC PR 3 merged) | 2026-12-20 to 12-24 |
| 7 | SSA and the proved allocator | done | |
| 8 | Optimisation slices | in progress (design merged; PR 1a in review) | 2027-01-05 to 01-31 |
| 9 | Further language slices | in progress (semantics) | 2026-12-24 to 2027-01-10 |
| 10 | Concurrency | in progress (design) | 2027-01-10 to 02-15 |
| 11 | Hardening and debug information | not started | 2027-01-10 to 01-31 |
| 12 | Real code at scale | not started | 2027-02-01 to 03-15 |
| 13 | AArch64 | not started | 2027-02-15 to 04-15 |

The main items left in each milestone that is not done, and what it
waits on. The full lists are in the design notes named, and the C
semantics' own gaps and restrictions are in `docs/C-SEMANTICS.md`.

- **4.** The intake has the integer types other than `__int128`,
  `unsigned __int128` and enumerated types; `_Bool`; `const` and
  `restrict`; structure layout and member access; the control flow of
  the first slice plus `do`, `for`, `switch` and `goto`; and some
  builtins; `void *` with pointer conversions (#221); and the
  decision-72 refusals (#279) (*Available*, below). The C semantics of
  most of the rest is on main, ahead of the compiler. In review:
  arrays initialised from string literals (#226), and the alignment of
  conversions to structure and union pointers (#441, for open issue
  #418). Left, in the semantics, the compiler and the intake:
  enumerated objects (open issue #416: no access in the semantics),
  the 128-bit types, the `_Bool` follow-ups (open issue #54),
  structures and unions as values and under the ABI (decision 50: C1
  merged as #284, C2 next), bit-fields, floats (3b-2h4 merged as #307;
  next the assembly PR, then selection and the pin flip that opens the
  intake; `docs/design/FLOATS.md`), string literals as expressions,
  varargs, `volatile`, and the other builtins, the object-size
  builtins among them. Some combinations stay refused after their
  slice opens, for example a volatile structure's member
  initialisation (open issue #289). Waits on nothing outside this
  repository.
- **5.** The Autoconf, CMake and Meson toy projects build and pass
  their own tests, with two workarounds, and the build-system harness
  passes (*Available*, below). The driver forwards gcc's dependency
  options instead of re-deriving them (#378). In review: the driver
  fixes of open issue #385 (#442). Left: the refusal of the placement
  attributes the frontend drops (#330); the rest of the driver flag set
  (`docs/DRIVER.md`; for example `-shared` and `-fPIC` wait on
  milestone 6, `-g` on milestone 11, `-O0` running no optional rule on
  milestone 8's PR 1a, #424, and `-ffunction-sections` and
  `-fdata-sections`); and the pinned real projects (`docs/TESTING.md`,
  *Build systems*). lean-cc refuses those with reasons: expat at
  configure, on Autoconf's C99 probe, which has a VLA (milestone 9);
  zlib at the intake (structures, initialisers, string literals);
  inih's build on `-fvisibility=hidden` (open issue #245), and its
  `ini.c` under `-fsyntax-only` at the intake. Waits on milestone 4's
  #226 and then string literals as expressions (not yet begun), VLAs
  and hidden visibility.
- **6.** PIE is done. Of the PIC shared-library series of
  `docs/design/CODE-MODELS.md` section 10, PR 2, `PT_GNU_RELRO` (#304),
  and PR 3, the code model in `Opts`, local aliases and the import
  call's lowering (#419), are merged. Left: PR 4, the shared-object
  reader and check; PR 5, the library statement, which waits on Kim's
  review; and PR 6, the driver (`-fpic`, `-shared`).
- **8.** The design is on main (#295, `docs/design/OPT.md`), with the
  first optional selection rules (#292). Next is PR 1, split as 1a,
  the optimisation level (#424: `Opts.optLevel`, the optional rules off
  at `-O0`, selection per unit, the level in the unit and AST records,
  so also open issue #412), and 1b, constant folding. Then
  `OPT.md` section 8's two tracks of passes, each proved or with a
  proved validator and each measured, until the runtime, code-size and
  compile-time targets are met. The exit criterion is ruled (`OPT.md`
  section 9, question 1, option (a)): the milestone stays open, its
  PRs landing alongside milestones 4 and 9, and closes on the first
  passing protocol verdict that meets `OPT.md` section 4.2. That needs
  every pinned workload built and measured under the protocol:
  after the rest of milestone 4 (strings, varargs),
  milestone 9's VLAs and atomics, a checked `-Wl,-E`, and, for the Lua
  workloads, computed `goto` (open issue kim-em/lean-c-frontend#229,
  then a compiler slice here).
- **9.** The C semantics of VLAs and `alloca`, TLS, atomics under the
  sequential semantics, inline assembly and `float`/`double _Complex`
  is on main; the intake refuses all of them. Left: their compiler
  support and proofs, the stack-bound certificate for VLAs and
  `alloca`, and the exit tests (lean-c-frontend's programs; for
  complex, the differential and ABI tests). Before each opens, its
  documented semantics and frontend gaps are fixed or refused; for
  complex, for example, compound assignment (open issue #288) and
  folded `__builtin_complex` sequencing (open issue #286). Waits on
  milestone 4's floats, varargs (the complex ABI test reads a complex
  argument through `va_arg`) and structures.
- **10.** The design note is in the open PRs #281 (part A, the memory
  model) and #149 (part B, stacked on it), with the stdio stream model
  in the draft #430, after #149. Volatile and union atomics,
  mixed-size atomics and `pthread_*` calls in a unit are refused at
  intake (open issue #371 tracks lifting the `pthread_*` refusal).
  Left: the C11-fragment memory model, the x86-TSO lifting, and the
  concurrency theorem with its preservation by every optimisation. The
  new theorem statements wait on Kim's review. The source machine and
  the TSO lifting wait only on the design; the compiler's part waits
  also on milestone 9's sequential atomics in the compiler.
- **11.** Not started as a slice: the hardening options with their
  guarantees, `-g` (line information and CFI for unwinding), DWARF
  variable locations with their validator, and the reproducibility
  test. `_FORTIFY_SOURCE` waits on the object-size builtins (milestone
  4).
- **12.** Not started: musl with libc-test, Redis or curl, CPython,
  SQLite's Tcl suite and the generated-C bootstrap test, each built and
  tested through `lean-cc`. The software tracker (`docs/TRACKER.md`)
  attempts a corpus today, but it is not this milestone's suite. Waits
  on milestones 4, 5, 6 and 9 for coverage, on 10 for threaded
  projects, and, for the bootstrap, on GNU static flexible-array
  initialisers in the frontend (open issue
  kim-em/lean-c-frontend#214).
- **13.** Not started: an AArch64 back end with AAPCS64 aggregates and
  varargs, relocations, FP/SIMD register preservation and an Arm
  floating-point environment. It is built on Kraken's AArch64 semantics
  and the companions' AArch64 instances.

Proposed, not yet in PLAN.md: milestone 14, C function specifications
and Lean-toolchain interop, in the open PR #236. Its image-check part
is designed separately in #293.

## Being worked on now

All of these are open PRs unless marked otherwise. Where a PR is
described in another section, it is only named here.

- Language slices (milestone 4): #226, #441.
- Driver (milestone 5): #442 (#385's fixes), #330 (placement
  attributes; milestones 4 and 5).
- Optimisation (milestone 8): #424 (PR 1a).
- Semantics, cross-cutting: #451 (signed `<<` as GCC defines it, #308),
  #457 (#440's first PR: tests and docs; the semantics change follows),
  and #312 (draft; #309's design) with #351 (draft, stacked on it, its
  semantics change).
- Image check: #452 (#447 and #426).
- Designs: #281, #149 and #430 (milestone 10), #293 (the AST-only image
  check, #290) and #236 (milestone 14).
- Docs: #460 (PLAN.md's stale CI trigger and pins, from open issue
  #363).
- Tooling: #459 (the tracker's unblocker rules for #279's five new
  intake codes, which `tests/tracker_test.py` on main requires), #411
  (`scripts/mutation_check.py`'s span parser, open issue #410; open
  issue #417 follows, spans from Lean's own parser), #206 (`-S` and
  `--emit-c-unit` print one text; pipefail-lint gaps).

## Issues of special interest to other sessions

Every issue here is open unless marked otherwise.

- **#290** (from verified_extern): the pieces its `lvcc-compile` and
  `lvcc` levels need, scheduled ahead of milestone order.
  - Item 1, `lvcc-compile`: on main (#298, `docs/LVCC-COMPILE.md`).
    `lean-cc -c` compiles one C source file and writes an AST record
    tying the object to its AST (`-fvcc-ast-record=`);
    `--check-ast-record=` checks one. Open issue #412: milestone 8's
    PR 1 (#424) bumps the record to version 2, with the optimisation
    level in its proof identity, a breaking change for consumers.
    Open issue #347 has pre-existing doc and driver items from #298's
    review.
  - Item 2, foreign `PT_TLS` in the image check: on main (#296).
    lean-cc's own units still refuse `_Thread_local`, and thread-local
    dynamic symbols stay refused. Open issue #328 has pre-existing
    image-check items from its review.
  - PIE linking: on main (#150, #169, #187).
  - #403, `-rdynamic` links: closed as not needed. A default Lake
    executable is not linked with `-rdynamic` (Lake adds it only with
    `supportInterpreter := true`, which verified_extern refuses).
  - The remaining blocker for a default Lake executable: lld's layout
    and lazy binding, which the check refuses today (milestone 14 in
    #236; open issue #244, lld and a standalone image check).
  - The AST-only image check and `CImplements.toImage`: designed in
    the open PR #293. Its implementation also waits on milestone 14's
    C-level statements (#236) and decision 50's C2.
- **#426** and its duplicate **#447** (bug): `--check-image=IMAGE
  --c-unit=FILE.c` with a declaration-only `FILE.c` checks nothing and
  exits 0. The theorems are unaffected; the other paths refuse or note
  this case. The fix is in review (#452).
- **#422**: in the planned concurrency model (#149), the stream calls
  the pinned glibc completes without the stream lock (a zero-size
  `fread` or `fwrite`, `fgets` with `n` of 1, `ungetc(EOF, s)`,
  `perror` on its temporary-stream path) give no C17 7.21.2p8
  ordering edge: less defined than C17, under decision 72. Open issue
  #420 is its sibling, for the caller-object accesses of stream calls.
- **#261** (from verified_extern): publish milestone 14's C-level part
  (`CImplements`, `CallInTotal`, `c_exec`) before `toImage`. Answered:
  the open PR #236 makes it milestone 14's first exit and closes the
  issue if it merges.
- **#308** (from a downstream verification project): adopt GCC's
  documented reading of signed `<<` (`1 << 31`, `-1 << 1`). In review
  as #451, which makes the C semantics GCC's two's-complement reading
  (`c17-137`) with the compiler unchanged. In constant expressions
  lean-cc still refuses these shifts (open issue #450).
- **#309** (from a downstream verification project): a failed
  placement at a call as a resource fault rather than undefined
  behaviour, so that unbounded or very deep recursion keeps its
  guarantees. The draft design PR #312 proposes dropping the placement
  bound for unrevealed blocks; its option (iii), the conservative
  `Placement` extension, is approved, and the draft #351 implements
  it; open issue #313 tracks the case of revealing an
  address with none left.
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
  after #284: until C2, a call in at an address the environment cannot
  call (`CallInTarget` fails, such as a static function whose address
  it never saw) is an excused environment violation.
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
  finds); nothing falls back to another compiler.
- **The intake** (`docs/design/SLICES.md`): the standard integer
  types (not `__int128`, `unsigned __int128` or enumerated types),
  `_Bool`, `const` and `restrict` on the slice's types (no `const`
  structure or union members), pointers, `void *` and the conversions
  between object pointer types (not arithmetic on `void *`),
  functions, globals, external calls including glibc functions such as
  `strlen`, `strcmp`, `puts`, `malloc`, `free` and `memset` (not yet
  `printf`, which needs varargs), `if`, `while`, `do`, `for`,
  `break`, `continue`, `switch`,
  labels and `goto`, structure and union objects with member access and
  pointers to them; and the builtins `__builtin_bswap16/32/64`,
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
  partial link (`-r`) makes an object, not an image: it is checked only
  when a later `lean-cc` final link of the kind above includes it and
  can replay its unit records. A final link by another driver is not
  checked. An image may carry another object's thread-local storage
  (one `PT_TLS`, as the Lean runtime brings); thread-local dynamic
  symbols are refused.
- **`lvcc-compile`** (`docs/LVCC-COMPILE.md`): `lean-cc -c` of one C
  file with `-fvcc-ast-record=` writes an AST record tying the object
  to its post-intake unit, and `--check-ast-record=` checks a record
  by replaying the pruning and the compile.
- **The C semantics** (`VerifiedCCSpec/C/`, `docs/C-SEMANTICS.md`) of
  the intake, plus, ahead of the compiler, most of what milestones 4
  and 9 add (structures and unions as values, bit-fields, floating
  point, varargs, volatile, the builtins, string literals, VLAs and
  `alloca`, TLS, atomics, inline assembly and complex types), with the
  gaps and restrictions that document lists. The open target semantics
  with the C events (`VerifiedCCSpec/Target/X64/Open.lean`,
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
  `--list` (`docs/TESTING.md`).
- **The software tracker**, a GitHub Pages site (`docs/TRACKER.md`):
  what `lean-cc` compiles, with package rows and only-blocker display
  (#270), and what unblocks the rest. Its published results are from
  an earlier main (`653d16dad`): it runs after a successful CI run on
  main, and hosted CI on main has failed since 2026-12-17, so its runs
  since have been skipped.
- **The benchmark protocol** (`docs/BENCHMARKS.md`, `bench/`) and its
  nightly runs on the pinned machine.

## Requests open upstream

Besides the frontend work named under milestones 8, 9 and 12
(kim-em/lean-c-frontend#229 and #214, and the frontend fix #286
tracks), nothing on main is blocked on another repository.

- kim-em/lean-verified-asm#14: a declarative specification of
  `Program.check`. The compiler proves the specification it needs
  itself (`VerifiedCC/Proof/Asm/CheckSpec.lean`), so this would only
  move that proof upstream.
- kim-em/lean-c-frontend#237: under the external preprocessor adapter,
  a host crash after a located error reads as an ordinary rejection. It
  matters only where C input uses the host preprocessor.

## Notes for consumers

- `docs/PROFILE.md` is version 0, a proposal. Each entry names its owning
  repository; owners please confirm or correct through a `cross-repo`
  issue.
- lean-c-frontend is the Lake package `LeanCFrontend` at the current
  pin. lean-verified-asm is pinned by the URL
  `kim-em/lean-verified-asm`.
