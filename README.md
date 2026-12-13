# lean-verified-c-compiler

[![CI](https://github.com/kim-em/lean-verified-c-compiler/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/kim-em/lean-verified-c-compiler/actions/workflows/ci.yml)

A verified optimising compiler from C to x86-64 Linux, written in Lean 4.
See `PLAN.md` for the goal and the plan, and `STATUS.md` for progress.

**Current state: milestone 1 (skeleton).** The driver and the test
harnesses exist; code generation is an unverified placeholder that compiles
only hand-built fixture ASTs. Nothing is verified yet.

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
lean-cc --fixture=two-unit/a --fixture=two-unit/b -o fixture && ./fixture
lean-cc -S --fixture=two-unit/a -o a.s
lean-cc -c --fixture=two-unit/b -o b.o --time-report=times.jsonl
```

C source input is elaborated by `lean-c-frontend` and checked against the
first language slice (`int`, pointers, functions, `if`/`while`, globals
and external calls): `lean-cc -fsyntax-only file.c` reports whether it is
in the slice, with the reasons if not. Code generation for C is not
implemented yet. Preprocessing (`-E`, `-M`, `-MM`) uses the host preprocessor.

## Testing and auditing

```bash
tests/run.sh               # end-to-end fixture (all lean-cc/gcc combinations), driver tests,
                           # and the quick modes of the differential and ABI harnesses
python3 -I tests/difftest/difftest.py run --seeds 0:1000   # differential testing (docs/TESTING.md)
python3 -I tests/difftest/difftest.py corpus --c-testsuite  # in-slice c-testsuite cases (bench/fetch.sh c-testsuite)
python3 -I tests/abi/abi.py run --seeds 0:200              # ABI interop, all four combinations
scripts/audit.sh           # no sorry, axiom, @[extern] or @[implemented_by] in this repository
scripts/audit-selftest.sh  # the audit catches each forbidden construct
scripts/check-axioms.sh    # #print axioms of the main theorems (scripts/main-theorems.txt)
scripts/statement-deps.sh  # what the main theorems' statements depend on is unchanged
scripts/kernel-check.sh    # the main theorems' closure, rechecked by nanoda, lean4lean and Lean
```

See `docs/design/HYGIENE.md` for what each proof-hygiene check does.

## Licence

Apache License 2.0; see `LICENSE` and `NOTICE`.
