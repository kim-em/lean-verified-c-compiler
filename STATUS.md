# Status of lean-verified-c-compiler

## Toolchain

`leanprover/lean4:v4.37.0-rc2` (see `docs/TOOLCHAIN.md`).

## Milestones complete

- 1 (skeleton and boundaries). The pinned-machine nightly benchmark job
  is set up (`docs/BENCHMARKS.md`, *Nightly runs*). The human waived the
  parity recheck of the performance thresholds (ledger decision 5).

Milestone 2 (the memory-bridge spike) is proved end to end down to Kraken
x86-64 (`VerifiedCC/Spike/EndToEnd.lean`, `spike_correct`) and is in
review in PR #6, which waits for the human (it adds the draft
`docs/TARGET-SEMANTICS.md` and the definitions it describes).

## Available

- *(milestone 1)* `lean-cc`: a GCC-compatible driver
  (`-c`, `-S`, `-E`, `-o`, `-x`, `-I/-D/-U/-include`, `-M` family, link
  arguments in order, response files, `--version`, `-dumpmachine`, …).
  It compiles the hand-built two-translation-unit fixture
  and the two integration-gate fixtures (`--fixture=two-unit/a`, `frontend-gate/a`, `asm-gate/a`, …, sources in `tests/fixtures/`) through an unverified
  placeholder backend that prints GAS text; `.c` input is rejected until
  `lean-c-frontend` is available.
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
  (the floats slice). The
  branch itself is pinned and in use (commit `75260379`).
- `lean-x86-float`: the C (Annex F) view of binary64 operations, in
  particular which NaN results `0.0 / 0.0` and NaN operands permit, and an
  evaluation function for constant folding (kim-em/lean-x86-float#6). Until
  then the spike's NaN-bits item uses a toy float model (`nanFM`) and is
  blocked on checking the folded NaN against the C view.
- `lean-c-frontend`: elaborated AST and `WellTyped` (its milestones 5 and
  6), for milestone 3.
- `lean-x86-64-asm`: frames and calls (its milestone 5,
  kim-em/lean-x86-64-asm#5), for milestone 3. Its milestones 3 and 4
  (instructions and encoding, program structure, code and link models) are
  on its `main`.


## Notes for consumers

- `docs/PROFILE.md` is version 0, a proposal. Each entry names its owning
  repository; owners please confirm or correct through a `cross-repo`
  issue.
