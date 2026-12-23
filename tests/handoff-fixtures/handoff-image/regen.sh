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
here="$root/tests/handoff-fixtures/handoff-image"
# Scratch under $TMPDIR, as tests/run.sh's scratch lint asks, but never on
# the RAM-backed /tmp (settled item 33): /var/tmp when TMPDIR is unset or
# names /tmp.
base=${TMPDIR:-/var/tmp}
case $base in /tmp|/tmp/*) base=/var/tmp ;; esac
work=$(mktemp -d "$base/handoff-image.XXXXXX")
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
# The tools run in the scratch directory, with it as TMPDIR, in the C
# locale (objdump's listing, ld's messages and every version banner), and
# without the environment variables that change ld's or the BFD
# library's target (LDEMULATION, GNUTARGET); ld's emulation is named.
# The assembler probed is the one gcc runs.
export LC_ALL=C LANG=C
unset LDEMULATION GNUTARGET
as_prog=$(gcc -print-prog-name=as)
link="ld -m elf_x86_64 -static --emit-relocs -z noseparate-code start.o u.o"
(
  cd "$work"
  export TMPDIR="$work/tmp"
  gcc -c u.s -o u.o
  gcc -c "$here/start.s" -o start.o
  $link -o image
  # The listing names the file it reads: read it as `image`, in the
  # scratch directory, so the listing does not depend on that
  # directory's name.
  objdump -d -z -w --insn-width=16 -- image > listing.txt
)
# Each probe is captured on its own, so a failing one fails the script.
first() { printf '%s\n' "${1%%$'\n'*}"; }
gcc_v=$(gcc --version)
as_v=$("$as_prog" --version)
ld_v=$(ld --version)
objdump_v=$(objdump --version)
{
  echo "gcc: $(first "$gcc_v")"
  echo "as: $(first "$as_v")"
  echo "ld: $(first "$ld_v")"
  echo "objdump: $(first "$objdump_v")"
  echo "link: $link"
} > "$work/tools.txt"
python3 -I "$here/gen.py" "$work/image" "$work/listing.txt" "$root/tests/lean/HandoffImage.lean" "$here/versions.txt" "$work/tools.txt"
