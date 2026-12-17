# Status of lean-verified-c-compiler

## Toolchain

`leanprover/lean4:v4.38.0-rc1` (see `docs/TOOLCHAIN.md`).

## Milestones complete

- 1 (skeleton and boundaries). The pinned-machine nightly benchmark job
  is set up (`docs/BENCHMARKS.md`, *Nightly runs*). The human waived the
  parity recheck of the performance thresholds (ledger decision 5).

- 2 (the memory-bridge spike): proved end to end down to Kraken x86-64
  (`VerifiedCC/Spike/EndToEnd.lean`, `spike_correct`, `spike_no_stuck`,
  `tiny_spike_correct`); PR #6, merged at `2374811`.

- 3 (the first slice): C in the first slice compiled by `lean-cc`
  through `Compile.compileUnit`, and proved end to end against the C
  semantics of the slice and Kraken x86-64, with the linked-image check
  on the driver's links. The four main theorems are proved and
  kernel-checked, with only `propext`, `Classical.choice` and
  `Quot.sound` (`Main/Theorems.lean`): `compile_refines`
  (`RefinesStatement`), `compile_no_stuck` (`NoStuckStatement`),
  `compile_safe` (`SafeStatement`) and `compile_total`
  (`TotalIntakeStatement`); PR #21, merged at `1b3b05f`.
  Known restrictions and deferred items:
  [#22](https://github.com/kim-em/lean-verified-c-compiler/issues/22),
  [#24](https://github.com/kim-em/lean-verified-c-compiler/issues/24),
  [#27](https://github.com/kim-em/lean-verified-c-compiler/issues/27),
  [#28](https://github.com/kim-em/lean-verified-c-compiler/issues/28),
  [#29](https://github.com/kim-em/lean-verified-c-compiler/issues/29),
  [#30](https://github.com/kim-em/lean-verified-c-compiler/issues/30),
  [#35](https://github.com/kim-em/lean-verified-c-compiler/issues/35),
  [#36](https://github.com/kim-em/lean-verified-c-compiler/issues/36),
  [#37](https://github.com/kim-em/lean-verified-c-compiler/issues/37),
  [#38](https://github.com/kim-em/lean-verified-c-compiler/issues/38),
  [#39](https://github.com/kim-em/lean-verified-c-compiler/issues/39),
  [#40](https://github.com/kim-em/lean-verified-c-compiler/issues/40).

- 7 (SSA and the proved allocator): SSA construction and destruction,
  the proved SSA-based register allocator and rule-based instruction
  selection with its coverage check, each proved and in the pipeline
  (`docs/design/SSA.md`, section 10; the last, PR 6c, #292); closed by
  #306. What it leaves open, and where each item lives, is in SSA.md's
  *Status*.

Milestone 4 (language slices) has started: *all the integer types* (lanes
A and A2, below) is in the intake, `_Bool` included.

Milestone 5 (the driver for real builds) has started: the Autoconf,
CMake and Meson toy projects configure, build and pass their tests with
`CC=lean-cc` (lane D, below); the pinned real projects fail cleanly,
waiting for the language slices.

## Available

- *(milestone 5, real builds)* `tests/build-systems/run.sh`: an
  Autoconf/Automake, a CMake and a Meson project (two translation units
  in a static library, two configure-time link probes, `make check`,
  `ctest`, `meson test`) configure, build and pass their tests with
  `CC=lean-cc`, with gcc's configuration headers, every object
  lean-cc's, gcc's dependency files and header-triggered rebuilds for the
  Autoconf and Meson projects (CMake, which does not identify lean-cc,
  writes no `-MD` files, so its dependency tracking is not compared), and both programs of each passing the
  linked-image check (`--check-image`). Two tool defaults wait for later
  milestones and are worked around, after checking that the default
  fails as an expected rejection: Autoconf's cross-compilation check
  (`FILE *`, the structs slice: configured as a cross build) and Meson's
  `-fPIC` for static libraries and `-g` (milestones 6 and 11:
  `-Db_staticpic=false -Ddebug=false`). The pinned real projects (expat,
  Autoconf; zlib, CMake; inih, Meson; tests/MANIFEST) build with gcc and
  fail cleanly with lean-cc, with the reasons summarised
  (docs/TESTING.md, *Build systems*). Driver: `-pthread` with C input is
  GCC's `-D_REENTRANT` (before the command line's `-D`/`-U`), no longer
  refused.

- *(milestone 4, qualifiers)* The intake accepts `const` and `restrict`
  at any level of a type (`Slice.sliceQuals`): `const` objects at file
  scope (in `.rodata` unless the initialiser holds an address) and
  automatic locals (block-scope statics, `const` or not, stay refused:
  `names.symbol`), `const` parameters, arrays of `const`
  elements, `const` structures and unions, pointers to `const`, `const`
  pointers, `restrict` pointers, and the qualification conversions
  (`char *` to `const char *`, C17 6.3.2.3p2). Calls of glibc's
  `<string.h>`, `<stdio.h>` and `<stdlib.h>` functions with `const` and
  `restrict` parameters (`strlen`, `strcpy`, `strcmp`, `puts`, `fopen`,
  ...) are in. Widened in place, so the four main theorems cover it with
  unchanged statements. Still outside: `volatile`, a structure or union
  with a `const` member (the semantics does not yet track `const` per
  member), and `volatile void *` (`const void *` is in since the
  `void *` slice; docs/design/SLICES.md, *Qualifiers*). Tests:
  `tests/intake/accept/const.c`, the glibc header check in
  `tests/run.sh`, difftest feature `+const`.
- *(milestone 4, integer types)* The intake (`Slice`, `Typed`) accepts
  every integer type but `__int128` and `unsigned __int128`: `_Bool`,
  `char`, `signed char`, `unsigned char`, `short`, `unsigned short`,
  `int`, `unsigned`, `long`, `unsigned long`, `long long`, `unsigned long
  long`, with the integer conversions, suffixed constants, `sizeof`,
  arithmetic at 32 and 64 bits signed and unsigned, shifts by any
  integer type, and pointer arithmetic with any index type. The intake is
  widened in place (docs/design/SLICES.md), so the four main theorems
  cover it with unchanged statements (their dependency goldens moved with
  `Slice`/`Typed`). Tests: `tests/intake/accept/ints.c`, semantics tests
  `VerifiedCC/C/SemTestsInts.lean`, intake tests
  `tests/lean/IntsTests.lean` with their mutations, difftest feature
  `+ints` (`tests/difftest/gen_ints.py`), the narrow-integer ABI test
  `tests/abi/narrow/`, and Cerberus probes p20 to p25. `_Bool` (lane A2):
  conversions to it compare with 0 (C17 6.3.1.2); a load of a byte other
  than 0 or 1 as `_Bool` is undefined; `_Bool` arguments and results
  follow the psABI (docs/PROFILE.md). Outside the intake: compound
  assignment and `++`/`--` on a `_Bool`, and definitions with a `_Bool`
  parameter (docs/C-SEMANTICS.md, *Restrictions of the supported
  domain*). Tests: `tests/lean/BoolTests.lean`,
  `tests/intake/accept/toBool.c`, the `_Bool` rows of
  `tests/abi/narrow/`, `_Bool` in `+ints`, Cerberus probes p31 and p32.
- *(milestone 4, `void *`)* The intake accepts `void *` objects,
  parameters, results, comparisons and truth values, and the conversions
  between pointer types of the slice, `void *` included, implicit or cast
  (C17 6.3.2.3p1, p7; no code: the value is kept), so calls of the C
  library's `malloc`, `free`, `memset` and `memcpy` from the real headers
  compile and run (`tests/intake/accept-libc/list.c`, a linked list of
  `malloc`'d nodes, linked with the C library; `accept-libc/memcpy.c`,
  the library's `memcpy` of a structure; `tests/intake/accept/voidptr.c`,
  `void *` across the ABI to a foreign allocator), with `const void *`
  as the const slice admits it. Still outside: arithmetic on `void *`,
  `volatile void *`, pointer–integer conversions. The library functions
  have no specific contracts in the repository (an environment that gives
  none has the default `Contract.any`): refinement covers the calls, and
  the safety corollary holds in any environment in which the program is
  safe, but the repository defines no libc environment guaranteeing, say,
  that a non-null result of `malloc(n)` with `n > 0` is writable, and the
  default does not, so the safety premise is the user's to establish
  for such programs. A comparison of a structure pointer with a
  converted `void *` on its right (`p == (0, v)`) is refused, the
  reverse order and a null pointer constant are in. Tests:
  `tests/lean/VoidPtrTests.lean` with its mutations
  (docs/design/SLICES.md, *`void *`*).
- *(milestone 1; full flag set from milestone 5's driver work)* `lean-cc`:
  a GCC-compatible driver for real builds (`docs/DRIVER.md`): the GCC flag
  families accepted and recorded, or rejected with the reason; `-Wl,`,
  `-Xlinker`, `-Wa,`, dependency files, `-save-temps`, `-v`, `-###`,
  `-print-*`, standard input, response files, mixed inputs in link order;
  the configure-time probes of Autoconf, CMake and Meson.
  Since milestone 3 it compiles C in the first slice through
  `Compile.compileUnit` (lean-c-frontend, the intake, lower, linearise,
  select, emit, the asm library's printer); a program outside the slice
  is rejected with the precise reasons (`-fsyntax-only` checks only). The
  two-translation-unit fixture, the two integration-gate fixtures
  (`tests/fixtures/`) and `tests/intake/accept` build and run as gcc's,
  linked with the C library and freestanding. The milestone-1 placeholder
  backend and the hand-built fixture ASTs are removed. The linked-image
  check runs, mandatory, on freestanding (`-nostdlib`) links and on links
  with the host C library (`-z now`; lane D's dynamic reader), PIE or
  not: the host gcc's default kind, or the user's `-pie` or `-no-pie`
  (milestone 6; docs/design/CODE-MODELS.md), so a hosted PIE also links
  under `-fvcc-require-image-check`. Only a user's `-static` or `-z lazy`
  link is not checked (a note, or a refusal under
  `-fvcc-require-image-check`; docs/TRUST.md).
- *(milestone 3)* `VerifiedCC.Frontend.Slice`: the decidable
  first-slice predicate `InSlice` over `CFrontend.Ast.Program`
  (`check` lists every reason a unit is outside the slice). `lean-cc`
  refuses a program that the frontend's own checker
  (`CFrontend.Check.checkWellTyped`) rejects before it checks the slice.
- *(milestone 3)* Linked programs (`VerifiedCCSpec/Target/X64/Link.lean`,
  `docs/design/LINKING.md`): static linking of our units with foreign
  pieces, read-only data in the image (`Image.readOnly`,
  `Loaded.readOnly`), the linked-image check `VerifiedCC/Target/LinkCheck.lean`,
  and the spike theorems restated for the image of a one-unit linked
  program (`VerifiedCC/Spike/LinkedSingle.lean`, `compile_correct_single`,
  `spike_correct_single`).
- *(milestone 3)* The C source semantics of the first slice over
  `CFrontend.Ast` (`VerifiedCC/C/`, `docs/C-SEMANTICS.md`), the source
  side of the main theorems.
- *(milestone 3)* The open target semantics with the C
  semantics' events (`VerifiedCCSpec/Target/X64/Open.lean`, `Open.lts`,
  `Open.closedLTS`; docs/TARGET-SEMANTICS.md, *The open semantics with
  the C events*): ABI-width values, `void` results, the environment's
  allocations and frees and observable I/O, `exit`/`abort` with their
  operations, `envStep`, calls in by address with a return address per
  call, the boot of `int main(void)`; the target side of the main
  theorems.
- *(milestone 3)* The main theorems (`Main/Theorems.lean`:
  `compile_refines`, `compile_no_stuck`, `compile_safe`, `compile_total`),
  their statements (`VerifiedCCSpec/Correctness.lean`: `RefinesStatement`,
  `NoStuckStatement`, `SafeStatement`, `TotalIntakeStatement`) and their
  composition from the lanes' lemmas (`Main/Compose.lean`: `Chain.refines`,
  `Chain.noStuck`, `total_of_passes`, `safe_of_refines`,
  `ProgressStatement.of_units`); the pipeline's checks between passes
  (`Compile.checkLowered`); the failure census `docs/COMPLETENESS.md`.
  `TotalStatement` is the totality schema, over an acceptance predicate
  (`VerifiedCCSpec/Correctness.lean`): every accepted unit compiles, and
  the objects of linked accepted units link with any foreign components
  fit for them (`ForeignFor`, `Placed`; `Main/LinkOk.lean`,
  `Main/Links.lean`, decision 53); `compile_total` proves its instance
  `TotalIntakeStatement` (the intake check, `Bounds` and `Names`).
  `TotalWTStatement`, its instance for units the frontend's `WellTyped`
  judgement accepts that are also in the first slice (`InSlice`) and
  satisfy `Bounds` and `Names`, for an admissible unit tag, is proved
  too (`compile_total_wt`, #28): it is not totality over all of the
  frontend's well-typed programs, only over those in the slice.
- *(milestone 3)* Proof hygiene (`docs/design/HYGIENE.md`): the axiom check
  on the main theorems (`scripts/check-axioms.sh`, list in
  `scripts/main-theorems.txt`), independent kernel checks
  (`scripts/kernel-check.sh`) and golden statement dependencies
  (`scripts/statement-deps.sh`, `tests/statement-deps/`) of the
  milestone-3 statements (`scripts/main-statements.txt`), proved or not.
- *(pending)* The integration gates of `lean-c-frontend` and
  `lean-verified-asm` (their milestone 2): the adapters from your public
  types live in this repository. When your elaborated AST (frontend) or
  program type and printer (asm) is on your `main`, open a `cross-repo`
  issue here naming the module and commit, and the adapter will be written
  on this side.
- *(milestone 1)* The benchmark protocol (`docs/BENCHMARKS.md`, `bench/`):
  `bench/fetch.sh`, `bench/run.sh` and `bench/compare.py`; gcc baselines
  measurable now, by hand. `compare.py --targets` gives a verdict only for
  protocol-grade results (target mode, quiet pinned host).
- *(milestone 3, harnesses)* Differential testing against gcc -O0
  (`tests/difftest/`, with a seed-reproducible first-slice program
  generator, sanitizer validation, a reducer, an interpreter hook, the
  delivery path through lean-cc's own link, and a corpus mode for
  c-testsuite and the frontend corpus) and ABI interop in all four
  lean-cc/gcc combinations (`tests/abi/`); see `docs/TESTING.md`. Slice
  membership is checked with `lean-cc -fsyntax-only`, and they test
  `lean-cc` (or gcc, as a self-test). Interpreter coverage is pending
  until the frontend's interpreter is connected.

## Waiting on

- `lean-verified-asm`: a declarative specification of `Program.check`
  (or sufficient conditions for `Program.check p = []`), for the proof
  that emission never fails (kim-em/lean-verified-asm#14), milestone 3.
- `lean-c-frontend`: `const.overflow` reported for static initialisers in
  system headers too, or the initialiser marked in the AST
  (kim-em/lean-c-frontend#20), so that `lean-cc` can reject such an
  overflow there as it does elsewhere (a known restriction until then,
  `docs/C-SEMANTICS.md`).
- Not blocking now: the complex slice's publication order, profile entry
  and mirrored table rows (kim-em/lean-c-frontend#11), agreed and
  scheduled after the frontend's milestones 3 to 13.

Pins updated by PR #66: `lean-verified-asm` `076f3f98` (its Milestone 13
split), Kraken `e250fa0b` (`integration`), and the float library under its
new Lake name `hardwarefloat` (`c4fd9b38`). The commits named in the next
paragraph are the earlier pins. The frontend's compatibility with
`hardwarefloat` is not yet checked.

No longer waiting: `lean-c-frontend`'s elaborator and its `WellTyped`
checker are on its `main`, which is pinned (`16f7e47f`); the C view of
binary64 that `lean-x86-float` was asked for (kim-em/lean-x86-float#6,
closed) is on its `main` (`X86Float/C/Permitted.lean` at the commit
pinned through Kraken, `6e4f0bc5`), to be imported with the floats slice,
when the spike's NaN-bits item moves off its toy float model (`nanFM`);
Kraken's scalar SSE instructions (`add`/`sub`/`mul`/`div`/`sqrt`/`min`/`max`
`ss`/`sd`, `ucomis*`/`comis*`, the conversions, the SSE bitwise operations;
kim-em/lean-verified-asm#6) with `lean-hardware-float` semantics, and the
asm library's SSE encoder, decoder and checker, are pinned (Kraken
`46dc5a28c` on its `integration` branch, which contains the scalar-SSE
commit `00992c82d` and is the commit `lean-verified-asm` pins;
`lean-verified-asm` `7fc52d3d`), so lean-verified-asm#6 can be closed; `lean-verified-asm`'s frames, calls and
the shared argument classifier (`X86Asm.Call.classify`, with
`X86Asm.Call.Properties`; its milestone 5) are in the pinned commit too,
and are used once code generation moves onto them (the floats and ABI
slices).

## Notes for consumers

- `docs/PROFILE.md` is version 0, a proposal. Each entry names its owning
  repository; owners please confirm or correct through a `cross-repo`
  issue.
- Dependency renames: `lean-c-frontend` is the Lake package `CFrontend`
  (library and namespace `CFrontend`, formerly `LeanCFrontend`), checked
  out under `.lake/packages/CFrontend`; `lean-x86-64-asm` is now the
  repository `kim-em/lean-verified-asm`, pinned by that URL, with its Lake
  package and library names unchanged (`docs/TOOLCHAIN.md`).
