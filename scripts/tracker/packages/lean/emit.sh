#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
#
# scripts/tracker/packages/lean/emit.sh ROOT GENDIR NAME: the generation
# step of the tracker's Lean-emitted C rows (programs.toml `gen`,
# docs/TRACKER.md). Run from the repository. It runs the toolchain
# lean-toolchain names, selected through elan explicitly (`elan run
# TOOLCHAIN lean`, whatever ELAN_TOOLCHAIN, an override or a `lean` ahead
# of elan's on PATH says), and refuses to go on
# unless its `lean --githash` is the commit of the [lean4-compile-bench]
# record in tests/MANIFEST, so the C, lean.h and the runtime all come from
# the revision the row names. LEAN_PATH is unset, so the modules
# (Init) are the toolchain's own, not the caller's. Writes:
#   GENDIR/NAME.c      tests/compile_bench/NAME.lean of the
#                      [lean4-compile-bench] record under ROOT, as C
#                      (`lean -c`)
#   GENDIR/lean        the toolchain's include/lean (lean.h), which the C
#                      includes as <lean/lean.h>; GENDIR is on every
#                      unit's include path
#   GENDIR/link-args   the link arguments, one per line: the toolchain's
#                      Lean runtime archives by path (libInit.a,
#                      libleanrt.a, each twice, as they refer to each
#                      other, then libcadical.a; a missing one is an
#                      error, never a library found elsewhere) and the
#                      static libraries it needs (libc++, libc++abi, GMP
#                      and libuv by path, those the toolchain ships),
#                      then -lpthread -ldl -lm
# Every compiler's row uses the same C and the same libraries. Written
# from lean's command-line interface: nothing was copied from Lean's
# sources.
set -euo pipefail
root=$1 gen=$2 name=$3
case "$name" in *[!a-z0-9_]*|"") echo "emit.sh: bad program name '$name'" >&2; exit 2 ;; esac
src="$root/tests/compile_bench"
unset LEAN_PATH
toolchain=$(tr -d '\n' < lean-toolchain)
want=$(sed -n '/^\[lean4-compile-bench\]$/,/^$/s/^revision: git \([0-9a-f]\{40\}\) .*/\1/p' tests/MANIFEST)
lean=(elan run "$toolchain" lean)
have=$("${lean[@]}" --githash)
if [ -z "$want" ] || [ "$have" != "$want" ]; then
  echo "emit.sh: $toolchain's lean is commit '$have', not the [lean4-compile-bench] record's '$want'" >&2
  exit 2
fi
# Lean reports an elaboration error on stdout: the collector keeps both
# streams and shows a failed step's tail.
"${lean[@]}" --root="$src" -c "$gen/$name.c" "$src/$name.lean"
prefix=$("${lean[@]}" --print-prefix)
# The toolchain's own lean.h, never another installation's that a
# compiler's include path would otherwise find.
if [ ! -f "$prefix/include/lean/lean.h" ]; then
  echo "emit.sh: $toolchain has no include/lean/lean.h (looked in $prefix)" >&2
  exit 2
fi
ln -s "$prefix/include/lean" "$gen/lean"
lib="$prefix/lib"
for a in libInit.a libleanrt.a libcadical.a; do
  if [ ! -f "$lib/lean/$a" ]; then
    echo "emit.sh: $toolchain has no $a (looked for $lib/lean/$a)" >&2
    exit 2
  fi
done
# The static libraries the runtime needs, those this toolchain ships
# (v4.38.0-rc1 ships no libgmp.a).
extra=()
for a in libc++.a libc++abi.a libgmp.a libuv.a; do
  [ -f "$lib/$a" ] && extra+=("$lib/$a")
done
rt="$lib/lean"
printf '%s\n' "$rt/libInit.a" "$rt/libleanrt.a" "$rt/libInit.a" "$rt/libleanrt.a" "$rt/libcadical.a" \
  "${extra[@]}" -lpthread -ldl -lm > "$gen/link-args"
