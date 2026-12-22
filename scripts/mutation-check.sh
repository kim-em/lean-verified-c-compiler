#!/usr/bin/env bash
# Mutation checks of the trusted code's regression tests (PLAN.md,
# *Testing*, item 10): the specification (VerifiedCCSpec/), the pinned
# frontend (LeanCFrontend), the driver (Driver/) and the linked-image check. For each mutation, copies the repository to a scratch directory
# (reflinked where the filesystem allows), applies the mutation there,
# builds the named regression test's module and expects it to fail in
# that test. The working tree is never modified. Not part of tests/run.sh
# and not run on pull requests: .github/workflows/mutation-weekly.yml runs
# it weekly in shards (--shard I/N). See docs/design/MUTATIONS.md.
# Usage: scripts/mutation-check.sh [-j N] [--full] [--keep] [--list] [--shard I/N] [ID...]
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
exec python3 -I "$root/scripts/mutation_check.py" "$@"
