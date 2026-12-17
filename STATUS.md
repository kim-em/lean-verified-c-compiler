# Status of lean-verified-c-compiler

As of 2026-12-17 21:31 AEDT, main at `4636a175a`.

Toolchain `leanprover/lean4:v4.38.0-rc1` (`docs/TOOLCHAIN.md`). Pins
(`lake-manifest.json`): lean-c-frontend `82abe900` (Lake package
`CFrontend`), lean-verified-asm `888f0308`, Kraken `35c1bf14`,
hardwarefloat `030807f8`.

## Milestones

The milestones are those of PLAN.md, *Milestones*. The dates are
estimates, from the pace on main: 2 merges on 2026-12-12, 10 on
12-13, 8 on 12-14, 19 on 12-15, 34 on 12-16 and 102 on 12-17, with many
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

- **4.** Integer types, `_Bool`, `const`/`restrict`, `do`/`for`,
  `switch`/`goto`, structure layout and member access, and the
  bit-count, overflow, `trap`/`unreachable` and constant-size
  `memcpy` builtins are in the intake. The C semantics of every other
  sub-slice is on main. The compiler and the intake are left for:
  structures and unions as values and under the ABI (the ABI relation,
  decision 50, #284 then C2), bit-fields, floats (#307, then the
  assembly PR, selection and the pin flip that opens the intake;
  `docs/design/FLOATS.md`), varargs, `volatile` and the remaining
  builtins. Waits on nothing outside this repository.
- **5.** The Autoconf, CMake and Meson toy projects build and pass
  their tests; the pinned real projects (expat, zlib, inih) still fail
  cleanly at the intake. Waits on milestone 4's slices and on
  string literals (#226) and `void *` (#221).
- **6.** PIE is done. Left: the PIC shared-library series of
  `docs/design/CODE-MODELS.md` section 10 (PR 2, `PT_GNU_RELRO`, is
  #304; then the compiler's local aliases, the shared-object reader and
  check, the library statement, and the driver), and foreign `PT_TLS`
  (#296). The library statement (PR 5) waits on Kim's review.
- **8.** The design is #295, which adds `docs/design/OPT.md`. The implementation
  slices wait on it. The performance targets can first be evaluated
  after milestone 9's VLA and atomics slices.
- **9.** The C semantics of VLAs and `alloca`, TLS, atomics under the
  sequential semantics, inline assembly and `float`/`double _Complex`
  is on main; the intake refuses all of them. Left: their compiler
  support and proofs, and the exit tests with lean-c-frontend's
  programs. Waits on the floats slice (for complex) and on milestone
  4's structures for parts of the ABI.
- **10.** The design note is #281 (part A, the memory model) and #149
  (part B, stacked on it). Its new theorem statements wait on Kim's
  review; implementation waits on the design.
- **11.** Not started. Nothing blocks it.
- **12.** Not started. The software tracker (`docs/TRACKER.md`)
  already compiles its programs with `lean-cc` and shows what blocks
  each. Waits on milestones 4, 5, 6 and 9 for coverage, and on 10 for
  threaded projects.
- **13.** Not started. It is built on Kraken's AArch64 semantics and
  the companions' AArch64 instances, and follows the x86-64 language
  slices.

Proposed, not yet in PLAN.md: milestone 14, C function specifications
and Lean-toolchain interop (#236, issues #237 to #249). Its image-check
part is designed separately in #293.

## Being worked on now

- #284: decision 50, PR C1, the ABI relation's C side. Next to merge.
- #307: floats PR 3b-2h4. To merge after #284.
- #298: `lvcc-compile`, an AST record for one C unit (#290, item 1).
- #294: repin lean-c-frontend `521a0a90` (the `LeanCFrontend` rename,
  #269) and lean-verified-asm `d905d0e3`.
- #305: hosted CI green on main.
- #270: tracker package rows and only-blocker display. A follow-up
  adding per-unblocker demo programs will be stacked on it.
- #267: the choice-oracle design (evaluation order, indeterminate
  values). Its proposed `Correctness.lean` text waits on Kim.
- #280: the C17-profile design, part 2 (typed blocks, abstract bytes,
  atomic aggregates).
- #281 and #149: the milestone 10 concurrency design.
- #295: the milestone 8 design.
- #226: arrays initialised from string literals in the intake.
- #221: `void *` and pointer conversions in the intake.
- #252: the driver refuses the C99 dialects; the for-clause intake
  tests follow the repinned frontend.
- #271: `scripts/dep_pins.py`, a check that the dependency checkouts
  are the pinned ones.
- #279: the decision-72 audit, keeping less-defined-than-C17 programs
  out at intake.
- #213 and #206: follow-up sweeps (`tests/run.sh` after the repin;
  `-S`/`--emit-c-unit` and pipefail-lint).
- #304 (`PT_GNU_RELRO`) and #296 (foreign `PT_TLS`), toward closing
  milestone 6.
- #293: the image-check design; its implementation waits on it.

## Issues of special interest to other sessions

- **#290** (from verified_extern): the pieces its `lvcc-compile` and
  `lvcc` levels need, scheduled ahead of milestone order. Open.
  - Item 1, `lvcc-compile` (one frozen unit compiled to an object and an
    AST record, with a statement of what the theorems give for it):
    #298.
  - Item 2a, the image check accepting another object's `PT_TLS`:
    #296.
  - Item 2b, PIE linking: on main.
  - Item 2c, the AST-only image check and `CImplements.toImage`:
    designed in #293; implementation PRs follow it.
- **#261** (from verified_extern): publish milestone 14's C-level part
  (`CImplements`, `CallInTotal`, `c_exec`) before `toImage`. Answered;
  #236 makes it milestone 14's first exit and closes the issue when it
  merges.
- **#308** (from a downstream verification project): adopt GCC's
  documented reading of signed `<<` (`1 << 31`, `-1 << 1`), perhaps as
  a `C.Profile` value. Open, no reply yet.
- **#309** (from a downstream verification project): a failed
  placement at a call as a resource fault rather than undefined
  behaviour, so that unbounded or very deep recursion keeps its
  guarantees. Open, no reply yet.
- **#269**: follow lean-c-frontend's `CFrontend` to `LeanCFrontend`
  rename. Addressed by #294.
- **#258** and **#215**: move C input to lean-c-frontend's built-in
  preprocessor. Open; C input uses the host preprocessor until then.
- **#26** and **#23** (from lean-c-frontend): compile its VLA and
  inline-assembly ASTs (milestone 9). The semantics is on main; the
  compiler support is not.
- **#118** (from lean-verified-asm): its program type and printer are
  on its `main`. The compiler already emits through them; the issue is
  open with no reply.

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
  lean-verified-asm. A program outside the intake is refused with
  every reason; nothing falls back to another compiler.
- **The intake** (`docs/design/SLICES.md`): every integer type but
  `__int128`, `_Bool`, `const` and `restrict` at any level, pointers,
  functions, globals, external calls including glibc's `<string.h>`,
  `<stdio.h>` and `<stdlib.h>` functions, `if`, `while`, `do`, `for`,
  `break`, `continue`, `switch`, labels and `goto`, structure and union
  objects with member access and pointers to them, and the builtins
  listed under milestone 4 above.
- **The main theorems**, proved and kernel-checked with only `propext`,
  `Classical.choice` and `Quot.sound` (`Main/Theorems.lean`):
  `compile_refines`, `compile_no_stuck`, `compile_safe` and
  `compile_total`, with their statements in
  `VerifiedCCSpec/Correctness.lean`; also `compile_total_wt`. They
  cover the whole intake, separate compilation with foreign
  components, and the compiled objects linking. Proof hygiene
  (`docs/design/HYGIENE.md`): the axiom check, independent kernel
  checks and golden statement dependencies.
- **The linked-image check**, mandatory on freestanding links and on
  links with the host C library (`-z now`), PIE or not (the host gcc's
  default, or `-pie`/`-no-pie`). A `-static` or `-z lazy` link is not
  checked: a note, or a refusal under `-fvcc-require-image-check`
  (`docs/TRUST.md`).
- **The C semantics** (`VerifiedCCSpec/C/`, `docs/C-SEMANTICS.md`) of
  the intake, plus, ahead of the compiler, structures and unions as
  values, bit-fields, floating point, varargs, volatile, the builtins,
  string literals, VLAs and `alloca`, TLS, atomics, inline assembly and
  complex types. The open target semantics with the C events
  (`VerifiedCCSpec/Target/X64/Open.lean`, `docs/TARGET-SEMANTICS.md`).
- **Real builds**: `tests/build-systems/run.sh` configures, builds and
  tests an Autoconf, a CMake and a Meson project with `CC=lean-cc`,
  each program passing the linked-image check.
- **Testing**: differential testing against gcc `-O0`
  (`tests/difftest/`), ABI interop in all four lean-cc/gcc combinations
  (`tests/abi/`), the mutation checks of the trusted code
  (`docs/design/MUTATIONS.md`), and `tests/run.sh` with `--only` and
  `--list` (`docs/TESTING.md`).
- **The software tracker**, a GitHub Pages site (`docs/TRACKER.md`):
  what `lean-cc` compiles, and what unblocks the rest.
- **The benchmark protocol** (`docs/BENCHMARKS.md`, `bench/`) and its
  nightly runs on the pinned machine.

## Waiting on

- lean-verified-asm: a declarative specification of `Program.check`,
  for the proof that emission never fails (kim-em/lean-verified-asm#14).
- lean-c-frontend: a host crash after a located error, under the
  external preprocessor, reads as an ordinary rejection
  (kim-em/lean-c-frontend#237).

## Notes for consumers

- `docs/PROFILE.md` is version 0, a proposal. Each entry names its owning
  repository; owners please confirm or correct through a `cross-repo`
  issue.
- lean-c-frontend is the Lake package `CFrontend` at the current pin; it
  becomes `LeanCFrontend` with #294. lean-verified-asm is pinned by the
  URL `kim-em/lean-verified-asm`.
