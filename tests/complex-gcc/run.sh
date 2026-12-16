#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# Build tests/complex-gcc/profile.c with a GCC of 12 or later (CC, default
# gcc) at -O0 and run it on N operand quadruples (default 20000000).
set -euo pipefail
cc=${CC:-gcc}
n=${1:-20000000}
# GCC 11 and older divide without the scaling, so the profile does not
# describe them: refuse them up front rather than report mismatches.
# Clang also defines __GNUC__ (as 4) but divides differently: require GCC.
macros=$("$cc" -dM -E -x c /dev/null)
if ! grep -q '^#define __GNUC__ ' <<<"$macros" || grep -q '^#define __clang__ ' <<<"$macros"; then
  echo "$cc is not GCC; the profile check needs GCC 12 or later: set CC (e.g. CC=gcc14-gcc)" >&2
  exit 2
fi
major=$("$cc" -dumpversion | cut -d. -f1)
if ! [[ "$major" =~ ^[0-9]+$ ]] || (( major < 12 )); then
  echo "$cc is GCC $("$cc" -dumpversion); the profile check needs GCC 12 or later: set CC (e.g. CC=gcc14-gcc)" >&2
  exit 2
fi
dir=$(mktemp -d "${TMPDIR:-/var/tmp}/complex-gcc.XXXXXX")
trap 'rm -rf "$dir"' EXIT
"$cc" -O0 -ffp-contract=off -static-libgcc "$(dirname "$0")/profile.c" -o "$dir/profile" -lm
"$dir/profile" "$n"
