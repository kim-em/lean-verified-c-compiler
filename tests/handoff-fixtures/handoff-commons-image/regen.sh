#!/bin/bash
# Regenerates the Handoff commons image fixture, tests/lean/HandoffCommonsImage.lean,
# and versions.txt beside this script (issue #1167): the compiled unit of
# tests/lean/CompiledLoadedTests.lean with its lean-cc unit note, as the
# driver writes it (scripts/HandoffCommonsImageEmit.lean, stage `asm`),
# assembled by gcc, linked by GNU ld with the Handoff image fixture's
# start.s (read, not changed) into a static executable with a link map,
# and from the same two objects into a position-independent executable
# (`ET_DYN`, with a program interpreter, issue #1179) with its own map;
# objdump's listing of each; and the driver's evidence of each link
# (`CheckImage.commonInputs`, stage `inputs`). The scratch directory is
# under /var/tmp. Nothing here runs either image.
#
# With --check, writes into the scratch directory instead and fails unless
# the result is byte for byte the checked-out tests/lean/HandoffCommonsImage.lean
# and versions.txt. Run from anywhere. Every tool runs in the C locale (GNU
# ld's map headings, which the evidence collection reads, and the tools'
# version banners are translated otherwise), and the link names its
# emulation, with GNUTARGET, LDEMULATION and LD_RUN_PATH (which GNU ld
# records in the PIE as DT_RUNPATH) cleared.
set -euo pipefail
check=0
case "$#:${1:-}" in
  0:) ;;
  1:--check) check=1 ;;
  *) echo "usage: $0 [--check]" >&2; exit 2 ;;
esac
export LC_ALL=C LANG=C
unset GNUTARGET LDEMULATION LD_RUN_PATH
root=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
here="$root/tests/handoff-fixtures/handoff-commons-image"
start="$root/tests/handoff-fixtures/handoff-image/start.s"
# Scratch under $TMPDIR, as tests/run.sh's scratch lint asks, but never on
# the RAM-backed /tmp (settled item 33): /var/tmp when TMPDIR is unset or
# names /tmp (as handoff-image/regen.sh does).
base=${TMPDIR:-/var/tmp}
case $base in /tmp|/tmp/*) base=/var/tmp ;; esac
work=$(mktemp -d "$base/handoff-commons-image.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/link" "$work/pie" "$work/tmp"
cd "$root"
# The script's `main`, run by `lake lean` on a copy of it in the scratch
# directory that ends by evaluating `main` (`lake lean` reads its imports
# from the build, also when they are only in Lake's artifact cache, which
# `lake env lean --run` does not). The evaluating command stays out of the
# repository's Lean sources, whose EVAL_WORDS tokens
# scripts/mutation_check.py limits to its EVAL_EXEMPT list.
{ cat scripts/HandoffCommonsImageEmit.lean; printf '\n#%s main\n' eval; } > "$work/Emit.lean"
# emit STAGE OUT [DIR]: the stage, for the link in DIR (default the
# executable's).
emit() {
  local dir=${3:-$work/link}
  HANDOFF_COMMONS_STAGE="$1" HANDOFF_COMMONS_OUT="$2" HANDOFF_COMMONS_ASM="$work/link/u.s" \
    HANDOFF_COMMONS_IMAGE="$dir/image" HANDOFF_COMMONS_MAP="$dir/map.txt" \
    HANDOFF_COMMONS_DIR="$dir" TMPDIR="$work/tmp" lake lean "$work/Emit.lean"
}
emit asm "$work/link/u.s"
# The link runs in its directory, with relative input names, so that the
# map names no scratch path.
(cd "$work/link" && gcc -c u.s -o u.o && cp -- "$start" start.s && gcc -c start.s -o start.o &&
  ld -m elf_x86_64 -static --emit-relocs -z noseparate-code -Map=map.txt start.o u.o -o image)
# The PIE: the same two objects, linked in a directory of its own (so its
# map names the same relative inputs).
cp -- "$work/link/u.o" "$work/link/start.o" "$work/pie/"
(cd "$work/pie" && ld -m elf_x86_64 -pie -dynamic-linker /lib64/ld-linux-x86-64.so.2 -z now --emit-relocs \
  -z noseparate-code -Map=map.txt start.o u.o -o image)
# The listing names the file it reads: read each as `image`.
(cd "$work/link" && objdump -d -z -w --insn-width=16 -- image) > "$work/listing.txt"
(cd "$work/pie" && objdump -d -z -w --insn-width=16 -- image) > "$work/pie-listing.txt"
emit inputs "$work/inputs.txt"
emit inputs "$work/pie-inputs.txt" "$work/pie"
# The versions, each probe's failure failing the script; the assembler is
# the one gcc runs (`gcc -print-prog-name=as`), probed in the link
# directory, where gcc assembled the inputs (a relative tool search path
# is read from the current directory). The replay in stage `inputs`
# assembles in a scratch directory of its own.
gccv=$(cd "$work/link" && gcc --version); asv=$(cd "$work/link" && "$(gcc -print-prog-name=as)" --version)
ldv=$(cd "$work/link" && ld --version); objdumpv=$(cd "$work/link" && objdump --version)
{
  echo "gcc: ${gccv%%$'\n'*}"
  echo "as: ${asv%%$'\n'*}"
  echo "ld: ${ldv%%$'\n'*}"
  echo "objdump: ${objdumpv%%$'\n'*}"
  echo "link: ld -m elf_x86_64 -static --emit-relocs -z noseparate-code -Map=map.txt start.o u.o -o image"
  echo "PIE link: ld -m elf_x86_64 -pie -dynamic-linker /lib64/ld-linux-x86-64.so.2 -z now --emit-relocs -z noseparate-code -Map=map.txt start.o u.o -o image"
} > "$work/tools.txt"
if [ "$check" = 1 ]; then
  out="$work/HandoffCommonsImage.lean"; vers="$work/versions.txt"
else
  out="$root/tests/lean/HandoffCommonsImage.lean"; vers="$here/versions.txt"
fi
python3 -I "$here/gen.py" "$work/link" "$work/listing.txt" "$work/inputs.txt" "$work/pie" "$work/pie-listing.txt" \
  "$work/pie-inputs.txt" "$out" "$vers" "$work/tools.txt"
if [ "$check" = 1 ]; then
  cmp -- "$out" "$root/tests/lean/HandoffCommonsImage.lean"
  cmp -- "$vers" "$here/versions.txt"
  echo "handoff-commons-image: regeneration of both links matches the checked-out fixture and versions.txt"
fi
