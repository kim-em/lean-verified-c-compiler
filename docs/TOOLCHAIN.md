# Toolchain

## Lean

`leanprover/lean4:v4.37.0-rc2`, recorded in `lean-toolchain`.

The same toolchain is used by all four repositories (`lean-x86-float`,
`lean-c-frontend`, `lean-x86-64-asm`, `lean-verified-c-compiler`) and by
Kraken, so everything builds in one Lake process. The toolchain is bumped
only for all four repositories and Kraken at once (PLAN.md, *Ground rules*).

## Dependencies

The whole dependency graph is pinned by commit in `lake-manifest.json`.
Dependencies are fetched from their public GitHub repositories, never
through local paths. Bumping a pin is an ordinary commit that CI checks,
and only to commits on the producer's `main` with green CI. The one
exception is `lean-c-frontend`, whose `main` has no elaborator yet: at the
human's request the compiler builds on its pull-request branches as they
appear, here `m4-expr`.

| Dependency | Source | Pin | Status |
|---|---|---|---|
| Lean core and `Std` | the toolchain | `v4.37.0-rc2` | in use |
| `lean-c-frontend` | branch `m4-expr` of `github.com/kim-em/lean-c-frontend` | `d66eb89e08112ea4818d175e4995a206a7cadceb` | in use: the driver elaborates C input with it, and `VerifiedCC/Frontend/Slice1.lean` checks its AST against the first slice. Its AST is not yet stable |
| `lean-x86-float` | `github.com/kim-em/lean-x86-float` | — | not yet depended on (no code published) |
| `lean-x86-64-asm` | `main` of `github.com/kim-em/lean-x86-64-asm` | `49b9461f08014fa88b5c657edb57d7acb6ca33f7` | pinned; not yet imported. It pins Kraken `b20d1148`, the same commit as here (Lake takes one revision per package, and this repository's pin wins) |
| Kraken | branch `integration` of `github.com/kim-em/kraken` (the `bump/v4.37.0-rc2` branch, `75260379`, plus the `lean-x86-64-asm` agent's topic branches) | `b20d11486cdf6d99aa35d95b69d41e90d2d63a5f` | pinned in `lakefile.toml`, at the commit `lean-x86-64-asm` pins; only the modules the compiler imports are built (Kraken's test modules use relative paths) |

Once upstream Kraken `main` (`github.com/AeneasVerif/kraken`) is on
`v4.37.0-rc2` or later, switch back to upstream `main`.

No Mathlib.

## Host tools

The milestone-1 driver delegates preprocessing, assembly and linking to the
host `gcc` (and through it `as` and `ld`). For C input, `lean-c-frontend`
runs the host `gcc` as its external preprocessor, as its
`docs/PREPROCESSING.md` specifies. CI uses the `gcc` and binutils
of `ubuntu-latest`; the benchmark machine's versions are pinned in
`docs/BENCHMARKS.md`.
