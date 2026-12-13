# Status of lean-verified-c-compiler

## Toolchain

`leanprover/lean4:v4.37.0-rc2` (see `docs/TOOLCHAIN.md`).

## Milestones complete

- 1 (skeleton and boundaries). The pinned-machine nightly benchmark job
  is set up (`docs/BENCHMARKS.md`, *Nightly runs*). The human waived the
  parity recheck of the performance thresholds (ledger decision 5).

- 2 (the memory-bridge spike): proved end to end down to Kraken x86-64
  (`VerifiedCC/Spike/EndToEnd.lean`, `spike_correct`, `spike_no_stuck`,
  `tiny_spike_correct`); PR #6, merged at `2374811`.

Milestone 3 (the first slice) is in progress: the dependencies, the
first-slice intake, linked programs, the draft C semantics and the proof
hygiene checks are in (below); code generation for C and its proof are
not.

## Available

- *(milestone 1)* `lean-cc`: a GCC-compatible driver
  (`-c`, `-S`, `-E`, `-o`, `-x`, `-I/-D/-U/-include`, `-M` family, link
  arguments in order, response files, `--version`, `-dumpmachine`, …).
  It compiles the hand-built two-translation-unit fixture
  and the two integration-gate fixtures (`--fixture=two-unit/a`, `frontend-gate/a`, `asm-gate/a`, …, sources in `tests/fixtures/`) through an unverified
  placeholder backend that prints GAS text. `.c` input is elaborated by
  `lean-c-frontend` and checked against the first slice; `-fsyntax-only`
  reports acceptance or the precise rejections, and code generation for C
  is not there yet.
- *(milestone 3, in progress)* `VerifiedCC.Frontend.Slice1`: the decidable
  first-slice predicate `InSlice1` over `LeanCFrontend.Ast.Program`
  (`check` lists every reason a unit is outside the slice).
- *(milestone 3, in progress)* Linked programs (`VerifiedCC/Target/Link.lean`,
  `docs/design/LINKING.md`): static linking of our units with foreign
  pieces, read-only data in the image (`Image.readOnly`,
  `Loaded.readOnly`), the linked-image check `VerifiedCC/Target/LinkCheck.lean`,
  and the spike theorems restated for the image of a one-unit linked
  program (`VerifiedCC/Spike/LinkedSingle.lean`, `compile_correct_single`,
  `spike_correct_single`).
- *(milestone 3, draft for review)* The C source semantics of the first
  slice over `LeanCFrontend.Ast` (`VerifiedCC/C/`, `docs/C-SEMANTICS.md`),
  definitions and tests only; no theorem uses it yet.
- *(milestone 3, draft for review)* The open target semantics with the C
  semantics' events (`VerifiedCC/Target/Open.lean`, `Open.lts`,
  `Open.closedLTS`; docs/TARGET-SEMANTICS.md, *The open semantics with
  the C events*): ABI-width values, `void` results, the environment's
  allocations and frees and observable I/O, `exit`/`abort` with their
  operations, `envStep`, calls in by address with a return address per
  call, the boot of `int main(void)`; definitions and tests only.
- *(milestone 3, in progress)* The statements of the main theorems
  (`Main/Correctness.lean`: `TotalStatement`, `RefinesStatement`,
  `NoStuckStatement`, `SafeStatement`) and their composition from the
  lanes' lemmas (`Main/Compose.lean`: `Chain.refines`, `Chain.noStuck`,
  `total_of_passes`, `safe_of_refines`, `ProgressStatement.of_units`);
  the pipeline's checks between passes (`Compile.checkLowered`); the
  failure census `docs/COMPLETENESS.md`. Not proved: the per-pass lemmas
  are the lanes', and the open premises of the composition are in
  COMPILER-ARCH.md, *Open points*.
- *(milestone 3)* Proof hygiene (`docs/design/HYGIENE.md`): the axiom check
  on the main theorems (`scripts/check-axioms.sh`, list in
  `scripts/main-theorems.txt`), independent kernel checks
  (`scripts/kernel-check.sh`) and golden statement dependencies
  (`scripts/statement-deps.sh`, `tests/statement-deps/`), also of the
  milestone-3 statements not yet proved (`scripts/main-statements.txt`).
- *(pending)* The integration gates of `lean-c-frontend` and
  `lean-x86-64-asm` (their milestone 2): the adapters from your public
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
  membership is checked with `lean-cc -fsyntax-only` once lean-cc has the
  frontend. They run against gcc as a self-test until `lean-cc` compiles
  C, then test `lean-cc` with no change. Interpreter coverage is pending
  until the frontend's interpreter is connected.

## Waiting on

- Kraken: scalar SSE instructions (`addsd`, `mulsd`, `divsd`, GPR/XMM
  moves) on the `bump/v4.37.0-rc2` branch, expected from `lean-x86-64-asm`
  milestone 3 (kim-em/lean-x86-64-asm#6), for floating point at the target
  (the floats slice). Kraken is pinned at `b20d1148` (its `integration`
  branch, which contains the `bump/v4.37.0-rc2` commit `75260379`), the
  commit `lean-x86-64-asm` pins.
- `lean-x86-float`: the C (Annex F) view of binary64 operations, in
  particular which NaN results `0.0 / 0.0` and NaN operands permit, and an
  evaluation function for constant folding (kim-em/lean-x86-float#6). Until
  then the spike's NaN-bits item uses a toy float model (`nanFM`) and is
  blocked on checking the folded NaN against the C view.
- `lean-c-frontend`: `WellTyped` and its checker (its milestones 5 and 6),
  and its elaborator on `main`, for milestone 3. Until then this repository
  pins its `m4-expr` branch (`d66eb89e`), at the human's request.
- `lean-x86-64-asm`: frames and calls (its milestone 5,
  kim-em/lean-x86-64-asm#5), for milestone 3. Its milestones 3 and 4
  (instructions and encoding, program structure, code and link models) are
  on its `main`.


## Notes for consumers

- `docs/PROFILE.md` is version 0, a proposal. Each entry names its owning
  repository; owners please confirm or correct through a `cross-repo`
  issue.
