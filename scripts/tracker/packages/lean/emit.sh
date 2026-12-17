#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
#
# scripts/tracker/packages/lean/emit.sh ROOT GENDIR NAME: the generation
# step of the tracker's Lean-emitted C rows (programs.toml `gen`,
# docs/TRACKER.md). Run from the repository, so that `lean` is the
# toolchain lean-toolchain names (through elan). Writes:
#   GENDIR/NAME.c      tests/compile_bench/NAME.lean of the
#                      [lean4-compile-bench] record under ROOT, as C
#                      (`lean -c`)
#   GENDIR/lean        the toolchain's include/lean (lean.h), which the C
#                      includes as <lean/lean.h>; GENDIR is on every
#                      unit's include path
#   GENDIR/link-args   the link arguments, one per line: the toolchain's
#                      Lean runtime (libInit, libleanrt, each twice, as
#                      they refer to each other) and the static libraries
#                      it needs (its CaDiCaL, then libc++, libc++abi, GMP
#                      and libuv by path, those the toolchain ships),
#                      then -lpthread -ldl -lm
# Every compiler's row uses the same C and the same libraries.
set -euo pipefail
root=$1 gen=$2 name=$3
case "$name" in *[!a-z0-9_]*|"") echo "emit.sh: bad program name '$name'" >&2; exit 2 ;; esac
src="$root/tests/compile_bench"
lean --root="$src" -c "$gen/$name.c" "$src/$name.lean" > /dev/null
prefix=$(lean --print-prefix)
ln -s "$prefix/include/lean" "$gen/lean"
lib="$prefix/lib"
# The static libraries the runtime needs, those this toolchain ships
# (v4.38.0-rc1 ships no libgmp.a).
extra=()
for a in libc++.a libc++abi.a libgmp.a libuv.a; do
  [ -f "$lib/$a" ] && extra+=("$lib/$a")
done
printf '%s\n' "-L$lib/lean" -lInit -lleanrt -lInit -lleanrt -lcadical \
  "${extra[@]}" -lpthread -ldl -lm > "$gen/link-args"
