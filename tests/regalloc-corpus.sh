#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# The register allocator's corpus test (RegallocTests.checkCorpus) run
# against the C sources as they are now. The build runs it too
# (`#eval` in VerifiedCC/Backend/X64/RegallocTests.lean), but a change
# to the C fixtures alone does not rebuild that module, so this script
# runs it again from tests/run.sh.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
work=$(mktemp -d "${TMPDIR:-/tmp}/regalloc-corpus.XXXXXX")
trap 'rm -rf "$work"' EXIT
LAKE_ARTIFACT_CACHE=false lake build VerifiedCC.Backend.X64.RegallocTests >/dev/null
printf 'import VerifiedCC.Backend.X64.RegallocTests\ndef main : IO Unit := VerifiedCC.Backend.X64.RegallocTests.checkCorpus\n' > "$work/Main.lean"
lake env lean --run "$work/Main.lean"
echo "regalloc corpus: ok ($(find tests/intake/accept -name '*.c' | wc -l) sources)"
