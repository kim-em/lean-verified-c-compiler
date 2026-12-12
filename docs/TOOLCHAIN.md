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
and only to commits on the producer's `main` with green CI.

| Dependency | Source | Pin | Status |
|---|---|---|---|
| Lean core and `Std` | the toolchain | `v4.37.0-rc2` | in use |
| `lean-c-frontend` | `github.com/kim-em/lean-c-frontend` | — | not yet depended on (no code published) |
| `lean-x86-float` | `github.com/kim-em/lean-x86-float` | — | not yet depended on (no code published) |
| `lean-x86-64-asm` | `github.com/kim-em/lean-x86-64-asm` | — | not yet depended on (no code published) |
| Kraken | branch `bump/v4.37.0-rc2` of `github.com/kim-em/kraken` | `75260379d082e8ceb7d87a13bfc7427e9c615609` | pinned in `lakefile.toml`; only `Kraken.X64.*` and `Kraken.OmniSemantics` are built (Kraken's test modules use relative paths and are not imported) |

Once upstream Kraken `main` (`github.com/AeneasVerif/kraken`) is on
`v4.37.0-rc2` or later, switch back to upstream `main`.

No Mathlib.

## Host tools

The milestone-1 driver delegates preprocessing, assembly and linking to the
host `gcc` (and through it `as` and `ld`). CI uses the `gcc` and binutils
of `ubuntu-latest`; the benchmark machine's versions are pinned in
`docs/BENCHMARKS.md`.
