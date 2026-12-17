# Status of lean-verified-c-compiler

As of 2026-12-17 21:44 AEDT, main at `366dc4a1c`.

Toolchain `leanprover/lean4:v4.38.0-rc1` (`docs/TOOLCHAIN.md`). Pins
(`lake-manifest.json`): lean-c-frontend `82abe900` (Lake package
`CFrontend`), lean-verified-asm `888f0308`, Kraken `35c1bf14`,
hardwarefloat `030807f8`.

## Milestones

The milestones are those of PLAN.md, *Milestones*. The dates are
estimates, from the pace on main: 1 merged PR on 2026-12-12, 10 on
12-13, 8 on 12-14, 19 on 12-15, 34 on 12-16 and 103 on 12-17, with many
merges a day landing in parallel. They assume that pace holds, and they
move with Kim's reviews where a milestone waits on one.

| # | Milestone | State | Estimate |
|---|---|---|---|
| 1 | Skeleton and boundaries | done | |
| 2 | The memory-bridge spike | done | |
| 3 | First slice | done | |
| 4 | Language slices | in progress | 2026-12-19 to 12-23 |
| 5 | Driver for real builds | in progress | 2026-12-21 to 12-27 |
| 6 | Code-model slices (PIE, then PIC) | in progress | 2026-12-19 to 12-22 |
| 7 | SSA and the proved allocator | done | |
| 8 | Optimisation slices | in progress (design) | 2027-01-05 to 01-31 |
| 9 | Further language slices | in progress (semantics) | 2026-12-24 to 2027-01-10 |
| 10 | Concurrency | in progress (design) | 2027-01-10 to 02-15 |
| 11 | Hardening and debug information | not started | 2027-01-10 to 01-31 |
| 12 | Real code at scale | not started | 2027-02-01 to 03-15 |
| 13 | AArch64 | not started | 2027-02-15 to 04-15 |

What remains of each milestone that is not done, and what it waits on:

- **4.** In the intake: the standard integer types, `_Bool`,
  `const`/`restrict` on slice types, `do`/`for`, `switch`/`goto`,
  structure layout and member access, and the bit-count, overflow,
  `trap`/`unreachable` and constant-size `memcpy` builtins. The C
  semantics of every other sub-slice is on main, with two gaps:
  enumerated objects and their ordinary integer conversions are outside
  it (enums at the ABI boundary and enum conversions with floating and
  complex types are in), and initialising a member of a volatile
  structure has no volatile event (open issue #289; the intake refuses
  it). Left: those gaps; and the compiler and intake for `__int128` and
  `unsigned __int128`, the `_Bool` follow-ups (parameters in
  definitions, compound assignment; open issue #54), structures and
  unions as values and under the ABI (the ABI relation, decision 50:
  C1 merged as #284, C2 next), bit-fields, floats (#307, then the
  assembly PR, selection and the pin flip that opens the intake;
  `docs/design/FLOATS.md`); varargs; `volatile`; and the remaining
  builtins, the object-size builtins among them. Waits on nothing
  outside this repository.
- **5.** The Autoconf, CMake and Meson toy projects build and pass
  their tests, with two workarounds (*Available*, below). Left: the rest
  of the driver flag set (`-shared` and `-fPIC` wait on milestone 6,
  `-g` on milestone 11, and `-O0` running no optional pass on milestone
  8's first PR), and the pinned real projects (`docs/TESTING.md`,
  *Build systems*). lean-cc refuses those with reasons: expat at
  configure, on Autoconf's C99 probe, which has a VLA (milestone 9);
  zlib at the intake (structures, initialisers, string literals); inih
  on `-fvisibility=hidden`, which the driver refuses (open issue #245),
  then at the intake. The harness's own checks on them fail on main,
  because it does not count intake diagnostics without a location
  (#305 fixes that). Waits on milestone 4's slices, arrays initialised
  from string literals (#226) and then string literals as expressions
  (not yet begun), `void *` (#221), VLAs and hidden visibility.
- **6.** PIE is done. Left: the PIC shared-library series of
  `docs/design/CODE-MODELS.md` section 10. PR 2, `PT_GNU_RELRO`, is
  #304; then come the compiler's local aliases, the shared-object
  reader and check, the library statement, and the driver. The library
  statement (PR 5) waits on Kim's review. Foreign `PT_TLS` (#296) is a
  #290 follow-up to PIE, not part of this exit.
- **8.** The design is the open PR #295, which adds
  `docs/design/OPT.md`. Left: every optimisation, each proved or with a
  proved validator, until the runtime, code-size and compile-time
  targets are met. The slices wait on the design. The protocol can
  first give a verdict once every pinned workload compiles: after the
  rest of milestone 4 (strings, `void *`, varargs), milestone 9's VLAs
  and atomics, a checked `-Wl,-E`, and computed `goto` for the Lua
  workloads (in lean-c-frontend, kim-em/lean-c-frontend#229, then a
  compiler slice here).
- **9.** The C semantics of VLAs and `alloca`, TLS, atomics under the
  sequential semantics, inline assembly and `float`/`double _Complex`
  is on main; the intake refuses all of them. Left: their compiler
  support and proofs, the stack-bound certificate for VLAs and
  `alloca`, and the exit tests (lean-c-frontend's programs; for
  complex, the differential and ABI tests). For complex, the semantics
  of compound assignment (open issue #288) and a frontend fix keeping
  folded `__builtin_complex` sequencing (open issue #286) come first.
  Waits on milestone 4's floats, varargs (the complex ABI test reads a
  complex argument through `va_arg`) and structures.
- **10.** The design note is in the open PRs #281 (part A, the memory
  model) and #149 (part B, stacked on it). Left: the C11-fragment
  memory model, the x86-TSO lifting, and the concurrency theorem with
  its preservation by every optimisation. The new theorem statements
  wait on Kim's review; the implementation waits on the design and on
  milestone 9's sequential TLS and atomics.
- **11.** Not started. All of it remains: the hardening options with
  their guarantees, `-g` (line information and CFI for unwinding), DWARF
  variable locations with their validator, and reproducibility. `_FORTIFY_SOURCE` waits on the object-size builtins
  (milestone 4).
- **12.** Not started. All of it remains: musl with libc-test, Redis or
  curl, CPython, SQLite's Tcl suite and the generated-C bootstrap test,
  each built and tested through `lean-cc`. The software tracker
  (`docs/TRACKER.md`) attempts a corpus today, but it is not this
  milestone's suite. Waits on milestones 4, 5, 6 and 9 for coverage,
  and on 10 for threaded projects.
- **13.** Not started. All of it remains: an AArch64 back end with
  AAPCS64 aggregates and varargs, relocations, FP/SIMD register
  preservation and an Arm floating-point environment. It is built on
  Kraken's AArch64 semantics and the companions' AArch64 instances.

Proposed, not yet in PLAN.md: milestone 14, C function specifications
and Lean-toolchain interop, in the open PR #236. Its image-check part
is designed separately in #293.

## Being worked on now

All of these are open PRs. PRs already described under a milestone or
an issue above or below are only listed here.

- Next to merge: #307 (floats 3b-2h4, the non-call expression steps
  proved at either intake flag; calls, the statement simulation and
  totality stay at floats off), then #298 (`lvcc-compile`, #290 item 1).
- #294: repin lean-c-frontend `521a0a90` (the `LeanCFrontend` rename)
  and lean-verified-asm `d905d0e3`.
- #305: makes hosted CI on main pass again (it fails on main now).
- #270: tracker package rows and only-blocker display; #311 (draft),
  stacked on it, adds per-unblocker demo programs and waits on an
  intake-diagnostic change.
- Designs: #267 (the choice oracle: evaluation order, indeterminate
  values; its proposed `Correctness.lean` text waits on Kim), #280 (the
  C17 profile, part 2: typed blocks, abstract bytes, atomic
  aggregates), #281 and #149 (milestone 10), #295 (milestone 8), #293
  (the image check, #290).
- Intake: #226 (arrays initialised from string literals), #221
  (`void *` and pointer conversions), #279 (the decision-72 audit,
  keeping less-defined-than-C17 programs out).
- Milestone 6 and #290: #304 (`PT_GNU_RELRO`, PIC PR 2), #296 (foreign
  `PT_TLS`).
- Follow-ups: #252 (the driver refuses the C99 dialects), #271
  (`scripts/dep_pins.py`, the dependency checkouts are the pinned
  ones), #213 (`tests/run.sh` after the repin), #206 (`-S` and
  `--emit-c-unit` print one text; pipefail-lint gaps).

## Issues of special interest to other sessions

Every issue here is open.

- **#290** (from verified_extern): the pieces its `lvcc-compile` and
  `lvcc` levels need, scheduled ahead of milestone order.
  - Item 1, `lvcc-compile` (one frozen unit compiled to an object and an
    AST record, with a statement of what the theorems give for it):
    open PR #298.
  - Item 2a, the image check accepting another object's `PT_TLS`:
    open PR #296.
  - Item 2b, PIE linking: on main. Merged: #150 (the PIE design and
    read-only address data in `.data`), #169 (the image check reads
    PIEs, with the transfer to the load bias), #187 (the driver follows
    the host gcc's PIE default).
  - Item 2c, the AST-only image check and `CImplements.toImage`:
    designed in the open PR #293; implementation PRs follow it.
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
- **#258** and **#215**: C input on lean-c-frontend's built-in
  preprocessor, with the separate-link replay fixed. On main, compiling
  C already uses the built-in preprocessor (the pinned frontend's
  default), and the replay of a recorded unit fails on relative paths;
  #305 fixes the replay, and #213 and #252 instead set the host
  preprocessor.
- **#26** and **#23** (from lean-c-frontend): compile its VLA and
  inline-assembly ASTs (milestone 9). The semantics is on main; the
  compiler support is not.
- **#248**: callbacks through function pointers from the environment
  (milestone 14). It also records what decision 50's C2 must restore
  after #284: a call in at a non-exported entry is an excused
  environment violation until then.
- Companion requests whose request is met on main but which are still
  open: **#2** and **#4** (the milestone-1 skeleton for the asm and
  frontend integration fixtures), **#5** (the shared SysV classifier's
  interface questions, answered), **#118** (lean-verified-asm's program
  type and printer, which the compiler emits through; no reply), and
  **#46** (lean-hardware-float's milestone 19 renames, already in the
  pinned `030807f8`), **#25** and
  **#33** (the asm and float-library renames, both in
  `lake-manifest.json`), and **#63** (the coordinated v4.37.0 bump,
  superseded: main is on v4.38.0-rc1).
- **#34** (from lean-hardware-float): record the release-tag policy,
  as amended by the owner: tag only once the plan is essentially
  complete. Not yet recorded here.

## Available

What works on main:

- **`lean-cc`**, a GCC-compatible driver (`docs/DRIVER.md`): the GCC
  flag families accepted and recorded, or refused with the reason;
  dependency files, `-save-temps`, `-v`, `-###`, `-print-*`, response
  files, mixed inputs in link order, and the configure-time probes of
  Autoconf, CMake and Meson. C inside the intake is compiled through
  `Compile.compileUnit`: lean-c-frontend, the intake, lowering, SSA
  construction and destruction, the proved register allocator,
  rule-based instruction selection, and emission through
  lean-verified-asm. A program outside the intake is refused with the
  reasons the driver reaches (the intake check lists every reason it
  finds); nothing falls back to another compiler.
- **The intake** (`docs/design/SLICES.md`): the standard integer
  types (not `__int128`, `unsigned __int128` or enumerated types),
  `_Bool`, `const` and `restrict` on the slice's types (no `const`
  structure or union members), pointers, functions, globals, external
  calls including glibc functions such as `strlen`, `strcmp` and `puts`
  (not yet `malloc`, which needs `void *`, nor `printf`, which needs
  varargs), `if`, `while`, `do`, `for`,
  `break`, `continue`, `switch`, labels and `goto`, structure and union
  objects with member access and pointers to them, and the builtins
  listed under milestone 4 above.
- **The main theorems**, proved and kernel-checked with only `propext`,
  `Classical.choice` and `Quot.sound` (`Main/Theorems.lean`):
  `compile_refines`, `compile_no_stuck`, `compile_safe` and
  `compile_total`, with their statements in
  `VerifiedCCSpec/Correctness.lean`; also `compile_total_wt`. They
  cover the whole intake and separate compilation with foreign
  components; `compile_total` also proves that the model's link
  (`Link.link`) of accepted units succeeds with any foreign components
  fit for them. Proof hygiene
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
  partial link (`-r`) makes an object, not an image; it is checked
  where the object is finally linked.
- **The C semantics** (`VerifiedCCSpec/C/`, `docs/C-SEMANTICS.md`) of
  the intake, plus, ahead of the compiler, structures and unions as
  values, bit-fields, floating point, varargs, volatile, the builtins,
  string literals, VLAs and `alloca`, TLS, atomics, inline assembly and
  complex types. The open target semantics with the C events
  (`VerifiedCCSpec/Target/X64/Open.lean`, `docs/TARGET-SEMANTICS.md`).
- **Real builds**: `tests/build-systems/run.sh` configures, builds and
  tests an Autoconf, a CMake and a Meson project with `CC=lean-cc`, and
  their programs pass the linked-image check at link time. Two defaults
  still fail and are worked around: Autoconf is configured as a cross
  build (its cross-compilation probe is refused for its string
  literals), and Meson runs
  with `-Db_staticpic=false -Ddebug=false` (`docs/TESTING.md`,
  *Build systems*). The recheck from unit records alone
  (`--check-image`) fails on main for the Autoconf and Meson programs:
  the replay misses relative source paths.
- **Testing**: differential testing against gcc `-O0`
  (`tests/difftest/`), ABI interop in all four lean-cc/gcc combinations
  (`tests/abi/`), the mutation checks of the trusted code
  (`docs/design/MUTATIONS.md`), and `tests/run.sh` with `--only` and
  `--list` (`docs/TESTING.md`).
- **The software tracker**, a GitHub Pages site (`docs/TRACKER.md`):
  what `lean-cc` compiles, and what unblocks the rest. Its published
  results are from an earlier main (`653d16dad`), because its job has
  not succeeded since.
- **The benchmark protocol** (`docs/BENCHMARKS.md`, `bench/`) and its
  nightly runs on the pinned machine.

## Requests open upstream

Nothing on main is blocked on another repository.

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
