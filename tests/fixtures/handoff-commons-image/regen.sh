#!/bin/bash
# Regenerates the Handoff commons image fixture, tests/lean/HandoffCommonsImage.lean,
# and versions.txt beside this script (issue #1167): the compiled unit of
# tests/lean/CompiledLoadedTests.lean with its lean-cc unit note, as the
# driver writes it (scripts/HandoffCommonsImageEmit.lean, stage `asm`),
# assembled by gcc, linked by GNU ld with the Handoff image fixture's
# start.s (read, not changed) into a static executable with a link map;
# objdump's listing of it; and the driver's evidence of that link
# (`CheckImage.commonInputs`, stage `inputs`). The scratch directory is
# under /var/tmp. Nothing here runs the image.
#
# With --check, writes into the scratch directory instead and fails unless
# the result is byte for byte the committed file and versions.txt.
# Run from anywhere, after `lake build CompiledLoadedTests Main Driver`.
set -euo pipefail
check=0
if [ "${1:-}" = "--check" ]; then check=1; fi
root=$(cd "$(dirname "$0")/../../.." && pwd)
here="$root/tests/fixtures/handoff-commons-image"
start="$root/tests/fixtures/handoff-image/start.s"
work=$(mktemp -d -p /var/tmp handoff-commons-image.XXXXXX)
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/link" "$work/tmp"
cd "$root"
emit() {
  HANDOFF_COMMONS_STAGE="$1" HANDOFF_COMMONS_OUT="$2" HANDOFF_COMMONS_ASM="$work/link/u.s" \
    HANDOFF_COMMONS_IMAGE="$work/link/image" HANDOFF_COMMONS_MAP="$work/link/map.txt" \
    HANDOFF_COMMONS_DIR="$work/link" TMPDIR="$work/tmp" lake lean scripts/HandoffCommonsImageEmit.lean
}
emit asm "$work/link/u.s"
# The link runs in its directory, with relative input names, so that the
# map names no scratch path.
(cd "$work/link" && gcc -c u.s -o u.o && cp -- "$start" start.s && gcc -c start.s -o start.o &&
  ld -static --emit-relocs -z noseparate-code -Map=map.txt start.o u.o -o image)
# The listing names the file it reads: read it as `image`.
(cd "$work/link" && LC_ALL=C LANG=C objdump -d -z -w --insn-width=16 -- image) > "$work/listing.txt"
emit inputs "$work/inputs.txt"
{
  echo "gcc: $(gcc --version | head -1)"
  echo "as: $(as --version | head -1)"
  echo "ld: $(ld --version | head -1)"
  echo "objdump: $(objdump --version | head -1)"
  echo "link: ld -static --emit-relocs -z noseparate-code -Map=map.txt start.o u.o"
} > "$work/tools.txt"
if [ "$check" = 1 ]; then
  out="$work/HandoffCommonsImage.lean"; vers="$work/versions.txt"
else
  out="$root/tests/lean/HandoffCommonsImage.lean"; vers="$here/versions.txt"
fi
python3 -I "$here/gen.py" "$work/link" "$work/listing.txt" "$work/inputs.txt" "$out" "$vers" "$work/tools.txt"
if [ "$check" = 1 ]; then
  cmp -- "$out" "$root/tests/lean/HandoffCommonsImage.lean"
  cmp -- "$vers" "$here/versions.txt"
  echo "handoff-commons-image: regeneration reproduces the committed fixture"
fi
