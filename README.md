# lean-verified-c-compiler

[![CI](https://github.com/kim-em/lean-verified-c-compiler/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/kim-em/lean-verified-c-compiler/actions/workflows/ci.yml)

A verified optimising compiler from C to x86-64 Linux, written in Lean 4.
See `PLAN.md` for the goal and the plan, and `STATUS.md` for progress.

**Current state: milestone 3 (first slice), in progress.** `lean-cc`
compiles C in the first language slice through the milestone-3 pipeline
(`Compile.compileUnit`), the function the main theorems are about; see
`STATUS.md` for what is proved.

## Lean toolchain

Pinned in `lean-toolchain`, currently `leanprover/lean4:v4.38.0-rc2`, tracking every Lean release
candidate and stable release. This repository, lean-hardware-float, lean-verified-asm,
lean-c-frontend and Kraken share one toolchain and are bumped together (PLAN.md,
*Ground rules*). Lake builds the whole workspace with this repository's toolchain;
during the `v4.38.0-rc2` bump some pinned companion commits still name an older
toolchain for their own standalone builds (`docs/TOOLCHAIN.md`, *Dependencies*). The bumps are kept current by an AI agent, see
[kim-em/toolchain-bumps](https://github.com/kim-em/toolchain-bumps).

## Building

Requires [elan](https://github.com/leanprover/elan) (the toolchain is
pinned in `lean-toolchain`) and a host `gcc` with binutils.

```bash
lake build              # the libraries, the build-time unit tests and lean-cc
```

The driver is `.lake/build/bin/lean-cc`; its options are documented in
`docs/DRIVER.md`.

## Using

```bash
cd tests/fixtures/two-unit
lean-cc a.c b.c -o fixture && ./fixture             # linked with the C library, linked-image check
lean-cc -S a.c -o a.s
lean-cc -c b.c -o b.o --time-report=times.jsonl
gcc -c -ffreestanding -fno-pic ../../freestanding/putchar.c -o putchar.o
lean-cc -nostdlib -fvcc-require-image-check a.c b.c putchar.o -o free && ./free   # linked-image check
```

C source input is elaborated by `lean-c-frontend`, checked against the
first language slice (`int`, pointers, functions, `if`/`while`, globals
and external calls) and compiled by `compileUnit`; a program outside the
slice is rejected with the reasons (`lean-cc -fsyntax-only file.c`
checks only). The linked-image check runs on every link of C the driver
makes, freestanding (`-nostdlib`) and with the host C library (a PIE or
not, as the host gcc's default is, or as `-pie`/`-no-pie` say); only a user's `-static` or `-z lazy` link is not
checked, and the driver says so (`docs/DRIVER.md`). Preprocessing (`-E`, `-M`, `-MM`) uses the
host preprocessor.

## Testing and auditing

```bash
tests/run.sh               # end-to-end fixtures and slice-1 programs (all lean-cc/gcc combinations,
                           # freestanding links with the linked-image check), driver tests,
                           # and the quick modes of the differential and ABI harnesses
tests/run.sh --list        # its areas (fixtures, separate-link, intake, driver, build-systems, ...)
tests/run.sh --only intake,driver  # just those areas: a PR's gate runs the areas it touches
                           # (each run clears tests/out first: name all the areas in one list)
python3 -I tests/difftest/difftest.py run --seeds 0:1000   # differential testing (docs/TESTING.md)
python3 -I tests/difftest/difftest.py corpus --c-testsuite  # in-slice c-testsuite cases (bench/fetch.sh c-testsuite)
python3 -I tests/abi/abi.py run --seeds 0:200              # ABI interop, all four combinations
scripts/audit.sh           # no sorry, axiom, @[extern] or @[implemented_by] in this repository
scripts/audit-selftest.sh  # the audit catches each forbidden construct
scripts/spec-imports.sh    # the specification (VerifiedCCSpec) imports nothing from the compiler
python3 -I scripts/dep_pins.py  # after lake build: each lake-manifest.json package's checkout is at its rev, clean, with origin configured as its URL
scripts/check-axioms.sh    # #print axioms of the main theorems (scripts/main-theorems.txt)
scripts/statement-deps.sh  # what the main theorems' statements depend on is unchanged
TMPDIR=/var/tmp scripts/kernel-check.sh  # the main theorems' closure, rechecked by con-leche, con-ron and Lean
                           # (its export is about 800 MB: give it a disk-backed TMPDIR where /tmp is tmpfs)
```

See `docs/design/HYGIENE.md` for what each proof-hygiene check does.

Hosted CI (`ci.yml`, started by pushes to `main`, a newer push replacing a
run still pending, and by manual dispatch) runs only the essentials: the build, `dep_pins.py`, the Cerberus witness's Lean
check modules, `audit.sh`, `check-axioms.sh`, `statement-deps.sh` and the
smoke subset `tests/run.sh --only fixtures,intake,emit,workflows`. The
whole of `tests/run.sh` and `audit-selftest.sh` run nightly (`nightly.yml`,
job `long`); see `docs/TESTING.md`, *CI*.

`scripts/dep_pins.py`'s threat model is accidental staleness only, meaning a
checkout left at an old revision, an uncommitted edit, or a wrong remote. Nobody
is crafting a hostile .lake/packages or git config. For each package of
`lake-manifest.json` it checks five things:
- the package directory exists;
- `git rev-parse HEAD` is the pinned rev;
- origin is configured as the manifest's URL;
- `git status --porcelain` is empty, ignoring `.lake/build`;
- the package's own requirements are locked in the manifest (skipped, with a
  note, for a Lean configuration or on Python older than 3.11; it needs Python 3.7
  or later).

Whether a build used stale outputs is out of scope: only a clean build settles that. When Lake's artifact cache is on
(`LAKE_ARTIFACT_CACHE`), it keys each output by its inputs, which already guards
against most staleness.

## Licence

Apache License 2.0; see `LICENSE` and `NOTICE`.
