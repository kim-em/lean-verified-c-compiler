# Status of lean-verified-c-compiler

As of 2026-12-18 00:03 AEDT, main at `81585640a`.

Toolchain `leanprover/lean4:v4.38.0-rc1` (`docs/TOOLCHAIN.md`). Pins
(`lake-manifest.json`): lean-c-frontend `82abe900` (Lake package
`CFrontend`), lean-verified-asm `888f0308`, Kraken `35c1bf14`,
hardwarefloat `030807f8`.

## Milestones

The milestones are those of PLAN.md, *Milestones*. The dates are
estimates, from the pace on main: 1 merged PR on 2026-12-12, 10 on
12-13, 8 on 12-14, 19 on 12-15, 34 on 12-16, 107 on 12-17 and 1 so far
on 12-18 (AEDT), with many merges a day landing in parallel. They assume that pace holds, and they
move with Kim's reviews where a milestone waits on one.

| # | Milestone | State | Estimate |
|---|---|---|---|
| 1 | Skeleton and boundaries | done | |
| 2 | The memory-bridge spike | done | |
| 3 | First slice | done | |
| 4 | Language slices | in progress | 2026-12-19 to 12-23 |
| 5 | Driver for real builds | in progress | 2026-12-20 to 12-26 |
| 6 | Code-model slices (PIE, then PIC) | in progress | 2026-12-19 to 12-22 |
| 7 | SSA and the proved allocator | done | |
| 8 | Optimisation slices | in progress (design) | 2027-01-05 to 01-31 |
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
  builtins (*Available*, below). The C semantics of most of the rest
  is on main, ahead of the compiler. Left, in the semantics, the
  compiler and the intake: enumerated objects, the 128-bit types, the
  `_Bool` follow-ups (open issue #54), structures and unions as values
  and under the ABI (decision 50: C1 merged as #284, C2 next),
  bit-fields, floats (#307, then the assembly PR, selection and the pin
  flip that opens the intake; `docs/design/FLOATS.md`), varargs,
  `volatile`, and the other builtins, the object-size builtins among
  them. Some combinations stay refused after their slice opens, for
  example a volatile structure's member initialisation (open issue
  #289). Waits on nothing outside this repository.
- **5.** The Autoconf, CMake and Meson toy projects build and pass
  their own tests, with two workarounds, and the build-system harness
  passes (#305; *Available*, below). Left: the rest of
  the driver flag set (`docs/DRIVER.md`; for example `-shared` and
  `-fPIC` wait on milestone 6, `-g` on milestone 11, `-O0` running no
  optional pass on milestone 8's first PR, and `-ffunction-sections`
  and `-fdata-sections`), the driver's slimming (open issue #324:
  forward gcc's dependency options instead of re-deriving them), and
  the pinned real projects
  (`docs/TESTING.md`, *Build systems*). lean-cc refuses those with
  reasons: expat at configure, on Autoconf's C99 probe, which has a VLA
  (milestone 9); zlib at the intake (structures, initialisers, string
  literals); inih's build on `-fvisibility=hidden` (open issue #245),
  and its `ini.c` under `-fsyntax-only` at the intake. Waits on
  milestone 4's slices, arrays initialised from string literals (#226)
  and then string literals as expressions (not yet begun), `void *`
  (#221), VLAs and hidden visibility.
- **6.** PIE is done. Left: the PIC shared-library series of
  `docs/design/CODE-MODELS.md` section 10. PR 2, `PT_GNU_RELRO`, is
  #304; then come the compiler's local aliases, the shared-object
  reader and check, the library statement, and the driver. The library
  statement (PR 5) waits on Kim's review. Foreign `PT_TLS` (#296) is a
  #290 follow-up to PIE, not part of this exit.
- **8.** Main already has the first optional selection rules (#292).
  The design of the rest is the open PR #295, which adds
  `docs/design/OPT.md`: the pass framework, then optimisations one at a
  time, each proved or with a proved validator, until the runtime,
  code-size and compile-time targets are met. The slices wait on the
  design. A complete runtime comparison needs every pinned workload
  built and measured under the protocol: after the rest of milestone 4
  (strings, `void *`, varargs), milestone 9's VLAs and atomics, a
  checked `-Wl,-E`, and, for the Lua workloads, computed `goto` (open
  issue kim-em/lean-c-frontend#229, then a compiler slice here).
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
  model) and #149 (part B, stacked on it). It was narrowed on
  2026-12-17: volatile and union atomics, mixed-size atomics and
  `pthread_*` calls in a unit are refused at intake. Left: the
  C11-fragment memory model, the x86-TSO lifting, and the concurrency theorem with
  its preservation by every optimisation. The new theorem statements
  wait on Kim's review. The source machine and the TSO lifting wait
  only on the design; the compiler's part waits also on milestone 9's
  sequential atomics in the compiler.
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

All of these are open PRs, except #324, an issue. Where a PR is
described in another section, it is only named here.

- Language slices (milestone 4): #221 (`void *` and pointer
  conversions), #226 (arrays initialised from string literals), #279
  (decision 72: new intake refusals for specific less-defined-than-C17
  cases; others are listed as not yet kept out), #321 (intake refusals
  of a comparison name the operand type), #307 (floats 3b-2h4, the
  expression step's parts and seams at the intake flag), #330 (the
  driver refuses the placement attributes the frontend drops:
  `noinit`, `persistent`, `retain`).
- Code model (milestone 6): #304 (`PT_GNU_RELRO`, PIC PR 2), #296
  (foreign `PT_TLS`, #290 item 2a).
- Driver (milestone 5): #298 (`lvcc-compile`, #290 item 1); the
  driver's slimming (#324) is starting, so far an issue only.
- Toolchain: #294, repin lean-c-frontend `521a0a90` (the
  `LeanCFrontend` rename) and lean-verified-asm `d905d0e3`.
- Designs: #280 (the C17 profile, part 2: typed blocks, abstract bytes,
  atomic aggregates), #267 (the choice oracle: evaluation order,
  indeterminate values; its proposed `Correctness.lean` text waits on
  Kim), #312 (draft; #309) and #351 (draft, stacked on it, its
  semantics change), #295 (milestone 8), #281 and #149 (milestone 10),
  #293 (the image check, #290) and #236 (milestone 14).
- Tracker and scripts: #311 (draft; per-unblocker demo programs; its
  base is #270's merged branch, and its floats demo waits on #321),
  #206 (`-S` and `--emit-c-unit` print one text; pipefail-lint gaps).

## Issues of special interest to other sessions

Every issue here is open.

- **#290** (from verified_extern): the pieces its `lvcc-compile` and
  `lvcc` levels need, scheduled ahead of milestone order.
  - Item 1, `lvcc-compile`: open PR #298. `lean-cc -c` compiles one C
    source file and writes an AST record tying the object to its AST;
    `--check-ast-record=` checks one. It documents what the theorems
    give for that unit. A frozen-AST compile API is #293's design.
  - Item 2a, the image check accepting another object's `PT_TLS`:
    open PR #296.
  - Item 2b, PIE linking: on main. Merged: #150 (the PIE design and
    read-only address data in `.data`), #169 (the image check reads
    PIEs, with the transfer to the load bias), #187 (the driver follows
    the host gcc's PIE default).
  - Item 2c, the AST-only image check and `CImplements.toImage`:
    designed in the open PR #293. Its implementation also waits on
    milestone 14's C-level statements (#236), decision 50's C2, and the
    frontend repin (#294).
  - A default Lake link also needs lld placement and other link
    settings the check refuses today; these are milestone 14 items in
    #236 (for example #244, lld and a standalone image check).
- **#261** (from verified_extern): publish milestone 14's C-level part
  (`CImplements`, `CallInTotal`, `c_exec`) before `toImage`. Answered:
  the open PR #236 makes it milestone 14's first exit and closes the
  issue if it merges.
- **#308** (from a downstream verification project): adopt GCC's
  documented reading of signed `<<` (`1 << 31`, `-1 << 1`), perhaps as
  a `C.Profile` value. Awaiting a maintainer answer.
- **#309** (from a downstream verification project): a failed
  placement at a call as a resource fault rather than undefined
  behaviour, so that unbounded or very deep recursion keeps its
  guarantees. A follow-up comment extends it to deep but terminating
  recursion. The draft design PR #312 proposes dropping the placement
  bound for unrevealed blocks and awaits a design choice; open issue
  #313 tracks the case of revealing an address with none left.
- **#269**: follow lean-c-frontend's `CFrontend` to `LeanCFrontend`
  rename. The open PR #294 does it.
- **#215**: C input on lean-c-frontend's built-in preprocessor. On
  main, compiling C uses it (the pinned frontend's default), and the
  replay of a recorded unit runs in the record's directory (#305,
  which closed #258). Left: protecting the preprocessor's real read set
  in the replay (open issue #315, P1), replay hardening (open issue
  #317), and what else the move needs (dependency scans, environment
  guards, prefix maps, `-save-temps`, dialect checks such as
  `#elifdef`), listed in the issue.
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
  structure or union members), pointers, functions, globals, external
  calls including glibc functions such as `strlen`, `strcmp`, `puts`,
  `malloc`, `free`, `memset` and `memcpy` (not yet `printf`, which needs
  varargs), `void *` and the conversions between pointer types of the
  slice, implicit or cast (C17 6.3.2.3p1, p7; not arithmetic on `void *`
  or pointer–integer conversions; the library functions have no
  contracts in the repository, so the safety premise for a program
  using `malloc`'s result is the user's to establish; some defined
  spellings are refused until subobject provenance, #361;
  SLICES.md, *`void *`*), `if`, `while`, `do`, `for`, `break`, `continue`, `switch`,
  labels and `goto`, structure and union objects with member access and
  pointers to them; and the builtins `__builtin_bswap16/32/64`,
  `clz`, `ctz` and `popcount` (with their `l` and `ll` forms),
  `__builtin_unreachable`, `__builtin_trap`, the overflow-checking
  builtins, and `__builtin_memcpy` with an integer literal or `sizeof`
  size from 0 to 4096, pointer operands of slice types, and its value
  discarded (SLICES.md, *Builtins*).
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
  checked.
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
  main, and its runs since have been skipped.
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
- lean-c-frontend is the Lake package `CFrontend` at the current pin; it
  becomes `LeanCFrontend` with #294. lean-verified-asm is pinned by the
  URL `kim-em/lean-verified-asm`.
