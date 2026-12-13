# Toolchain

## Lean

`leanprover/lean4:v4.37.0-rc2`, recorded in `lean-toolchain`.

The same toolchain is used by all four repositories (`lean-x86-float`,
`lean-c-frontend`, `lean-verified-asm`, `lean-verified-c-compiler`) and by
Kraken, so everything builds in one Lake process. The toolchain is bumped
only for all four repositories and Kraken at once (PLAN.md, *Ground rules*).

## Dependencies

The whole dependency graph is pinned by commit in `lake-manifest.json`.
Dependencies are fetched from their public GitHub repositories, never
through local paths. Bumping a pin is an ordinary commit that CI checks,
and only to commits on the producer's `main` with green CI. (Until its
milestones 3 and 4 reached its `main`, `lean-c-frontend` was pinned, at the
human's request, to its pull-request branch `m4-expr`; it is now on `main`.)

A dependency's Lake package name is what `lakefile.toml` requires and what
names its checkout under `.lake/packages/`: `CFrontend` for
`lean-c-frontend` (renamed from the repository's name; its library and
namespace are `CFrontend` too), and still `lean-x86-64-asm` for
`lean-verified-asm`, whose repository was renamed but whose package and
library (`LeanX86Asm`) keep their names until its milestone 13.

| Dependency | Source | Pin | Status |
|---|---|---|---|
| Lean core and `Std` | the toolchain | `v4.37.0-rc2` | in use |
| `lean-c-frontend` | `main` of `github.com/kim-em/lean-c-frontend` (Lake package `CFrontend`) | `16f7e47fa58359fba654218f4d0b6c52bb685c57` | in use: the driver elaborates C input with it, and `VerifiedCC/Frontend/Slice1.lean` checks its AST against the first slice, after the frontend's own `WellTyped` checker (`CFrontend.Check.checkWellTyped`) accepts it. Its AST is not yet stable |
| `lean-x86-float` | `github.com/kim-em/lean-x86-float` | — | not yet depended on (no code published) |
| `lean-verified-asm` (formerly `lean-x86-64-asm`) | `main` of `github.com/kim-em/lean-verified-asm` (Lake package `lean-x86-64-asm`) | `49b9461f08014fa88b5c657edb57d7acb6ca33f7` | pinned; not yet imported. It pins Kraken `b20d1148`, the same commit as here (Lake takes one revision per package, and this repository's pin wins) |
| Kraken | branch `integration` of `github.com/kim-em/kraken` (the `bump/v4.37.0-rc2` branch, `75260379`, plus the `lean-verified-asm` agent's topic branches) | `b20d11486cdf6d99aa35d95b69d41e90d2d63a5f` | pinned in `lakefile.toml`, at the commit `lean-verified-asm` pins; only the modules the compiler imports are built (Kraken's test modules use relative paths) |

Once upstream Kraken `main` (`github.com/AeneasVerif/kraken`) is on
`v4.37.0-rc2` or later, switch back to upstream `main`.

No Mathlib.

## Proof checkers

The proof-hygiene checks (PLAN.md, *Proofs* and *Testing* item 11;
`docs/design/HYGIENE.md`) use only binaries that ship in the
`v4.37.0-rc2` release toolchain itself (`$(lean --print-prefix)/bin`), so
they are pinned by `lean-toolchain` and nothing is fetched separately. The
toolchain's `src/CMakeLists.txt` at tag `v4.37.0-rc2` (Lean commit
`97c12b4b3a30da846df0acb6ea9bedffa21428ea`) records where each was built
from:

| Tool | Built from | Version check | Used by |
|---|---|---|---|
| `leanexport` | Lean core (`src/LeanExport`), NDJSON export format 3.1.0 | the format version in the export's first line | `scripts/kernel-check.sh` |
| `nanoda_bin` | `github.com/ammkrn/nanoda_lib`, commit `8de7e0c4ed3052745a7f8725164efd9e76d84c56` (crate version 0.4.31, Apache-2.0) | first line of `nanoda_bin --help`: `nanoda_bin 0.4.31` | `scripts/kernel-check.sh` |
| `lean4lean` | `github.com/Kha/lean4lean`, tag `lean4-bundle-4.35` (commit `456abe5015fc8f54ea595561fc39523d7733c93f` on 2026-12-13) | toolchain pin only (no version flag) | `scripts/kernel-check.sh` |
| `leanchecker`, `leanchecker-paranoid` | Lean core (`src/LeanChecker`) | toolchain pin | `scripts/kernel-check.sh` (`--paranoid` for the second) |

`scripts/kernel-check.sh` refuses to run if the nanoda version or the
export format differs, so a toolchain bump that changes them must update
this table. The Lean-hosted checkers (`lake check --paranoid`, which runs
the same tools under a `bwrap` sandbox) are not used: the code being
checked is this repository's own, so the sandbox buys nothing, and `bwrap`
is not available on every runner.

## Host tools

The milestone-1 driver delegates preprocessing, assembly and linking to the
host `gcc` (and through it `as` and `ld`). For C input, `lean-c-frontend`
runs the host `gcc` as its external preprocessor, as its
`docs/PREPROCESSING.md` specifies. CI uses the `gcc` and binutils
of `ubuntu-latest`; the benchmark machine's versions are pinned in
`docs/BENCHMARKS.md`.
