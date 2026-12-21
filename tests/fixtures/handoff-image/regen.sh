#!/bin/bash
# Regenerates the Handoff image fixture, tests/lean/HandoffImage.lean, and
# versions.txt beside this script (settled item 33 of issue #1076): the
# compiled unit of tests/lean/CompiledLoadedTests.lean, printed as the
# driver prints it (scripts/HandoffImageEmit.lean), assembled by gcc, linked by GNU ld with
# start.s into a static executable, and objdump's listing of it. The
# scratch directory is under /var/tmp. Nothing here runs the image.
# Run from anywhere.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
here="$root/tests/fixtures/handoff-image"
work=$(mktemp -d -p /var/tmp handoff-image.XXXXXX)
trap 'rm -rf -- "$work"' EXIT
cd "$root"
# `lake lean` builds (or restores from the artifact cache) the imports
# before it elaborates, which `lake env lean --run` does not; the scratch
# copy, outside the repo tree, ends in `#eval main` so the repo's file
# evaluates nothing when it is built. TMPDIR is a scratch directory
# because `lake lean` leaves a file there on every call (lean4#17238).
{ cat scripts/HandoffImageEmit.lean; printf '\n#eval main\n'; } > "$work/emit.lean"
mkdir "$work/tmp"
HANDOFF_ASM_OUT="$work/u.s" TMPDIR="$work/tmp" lake lean "$work/emit.lean"
gcc -c "$work/u.s" -o "$work/u.o"
gcc -c "$here/start.s" -o "$work/start.o"
ld -static --emit-relocs -z noseparate-code "$work/start.o" "$work/u.o" -o "$work/image"
# The listing names the file it reads: read it as `image`, in the scratch
# directory, so the listing does not depend on that directory's name.
(cd "$work" && LC_ALL=C LANG=C objdump -d -z -w --insn-width=16 -- image) > "$work/listing.txt"
{
  echo "gcc: $(gcc --version | head -1)"
  echo "as: $(as --version | head -1)"
  echo "ld: $(ld --version | head -1)"
  echo "objdump: $(objdump --version | head -1)"
  echo "link: ld -static --emit-relocs -z noseparate-code start.o u.o"
} > "$work/tools.txt"
python3 -I "$here/gen.py" "$work/image" "$work/listing.txt" "$root/tests/lean/HandoffImage.lean" "$here/versions.txt" "$work/tools.txt"
