#!/usr/bin/env bash
# Mutation checks of the semantics' regression tests (PLAN.md,
# *Validation*). For each mutation of a definition in Spike/Mem.lean,
# Spike/Lang.lean or Target/X64/Machine.lean, copies the repository to a scratch
# directory, applies the mutation there, builds the named regression test's
# module and expects it to fail in that test. The working tree is never
# modified. Not part of tests/run.sh: about a minute with the default four
# parallel jobs on a built tree, a few minutes with --full. See
# docs/design/MUTATIONS.md.
# Usage: scripts/mutation-check.sh [-j N] [--full] [--keep] [--list] [ID...]
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
exec python3 -I "$root/scripts/mutation_check.py" "$@"
