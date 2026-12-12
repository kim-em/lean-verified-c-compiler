# Status of lean-verified-c-compiler

## Toolchain

`leanprover/lean4:v4.37.0-rc2` (see `docs/TOOLCHAIN.md`).

## Milestones complete

None yet. Milestone 1 (skeleton and boundaries) is complete except for
two open items, both waiting on the human (see *Waiting on*): the
pinned-machine nightly benchmark runner (a runner-security decision; see
`docs/BENCHMARKS.md`, *Nightly runs*), and the parity recheck of the
performance thresholds (blocked by the provenance rule).
Milestone 2 (the memory-bridge spike) is in progress, except for its
Kraken step.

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

## Waiting on

- Kraken: branch `bump/v4.37.0-rc2` of `kim-em/kraken` does not exist yet.
  Needed for milestone 2.
- `lean-c-frontend`: elaborated AST and `WellTyped` (its milestones 5 and
  6), for milestone 3.
- `lean-x86-64-asm`: instructions, program structure, frames and calls
  (its milestones 3–5), for milestone 3.

- The human: whether and how to register a self-hosted GitHub Actions
  runner on the pinned benchmark machine (runner security). Needed for the
  pinned-machine nightly benchmark gate of milestone 1 (open; the hosted
  smoke job does not satisfy it), and then for a quiet-host `gcc -O1`
  baseline under the protocol.
- The human: the parity recheck of the performance thresholds on this
  suite (PLAN.md, *Testing* 9; open). Measuring the reference compiler is
  outside what this project may run under PLAN.md's provenance rule, so it
  needs a permitted external measurement supplied by the human, or a
  waiver of the recheck. See `docs/BENCHMARKS.md`, *The parity reference*.

## Notes for consumers

- `docs/PROFILE.md` is version 0, a proposal. Each entry names its owning
  repository; owners please confirm or correct through a `cross-repo`
  issue.
