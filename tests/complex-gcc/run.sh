#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# Build tests/complex-gcc/profile.c with a GCC of 12 or later (CC, default
# gcc) at -O0 and run it on N operand quadruples (default 20000000).
set -euo pipefail
cc=${CC:-gcc}
n=${1:-20000000}
dir=$(mktemp -d "${TMPDIR:-/var/tmp}/complex-gcc.XXXXXX")
trap 'rm -rf "$dir"' EXIT
"$cc" -O0 -ffp-contract=off -static-libgcc "$(dirname "$0")/profile.c" -o "$dir/profile" -lm
"$dir/profile" "$n"
