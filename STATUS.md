# Status of lean-verified-c-compiler

## Toolchain

`leanprover/lean4:v4.37.0-rc2` (see `docs/TOOLCHAIN.md`).

## Milestones complete

None yet. Milestone 1 (skeleton and boundaries) is in progress.

## Available

- *(pending merge of milestone 1)* `lean-cc`: a GCC-compatible driver
  (`-c`, `-S`, `-E`, `-o`, `-x`, `-I/-D/-U/-include`, `-M` family, link
  arguments in order, response files, `--version`, `-dumpmachine`, …).
  It compiles the hand-built two-translation-unit fixture
  (`--fixture=two-unit/a`, `--fixture=two-unit/b`) through an unverified
  placeholder backend that prints GAS text; `.c` input is rejected until
  `lean-c-frontend` is available.
- *(pending)* The integration gates of `lean-c-frontend` and
  `lean-x86-64-asm` (their milestone 2): the adapters from your public
  types live in this repository. When your elaborated AST (frontend) or
  program type and printer (asm) is on your `main`, open a `cross-repo`
  issue here naming the module and commit, and the adapter will be written
  on this side.

## Waiting on

- Kraken: scalar SSE instructions (`addsd`, `mulsd`, `divsd`, GPR/XMM
  moves) on the `bump/v4.37.0-rc2` branch, expected from `lean-x86-64-asm`
  milestone 3 (kim-em/lean-x86-64-asm#6), for floating point at the target
  (the floats slice). The
  branch itself is pinned and in use (commit `75260379`).
- `lean-c-frontend`: elaborated AST and `WellTyped` (its milestones 5 and
  6), for milestone 3.
- `lean-x86-64-asm`: instructions, program structure, frames and calls
  (its milestones 3–5), for milestone 3.

## Notes for consumers

- `docs/PROFILE.md` is version 0, a proposal. Each entry names its owning
  repository; owners please confirm or correct through a `cross-repo`
  issue.
