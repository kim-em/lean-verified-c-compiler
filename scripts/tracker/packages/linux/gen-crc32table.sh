#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
#
# scripts/tracker/packages/linux/gen-crc32table.sh ROOT GENDIR: the
# generation step of the tracker's linux-lib row (programs.toml `gen`,
# docs/TRACKER.md). Builds the kernel's own table generator,
# lib/gen_crc32table.c of the [linux-lib] record under ROOT, with the host
# compiler $CC, and writes its output to GENDIR/crc32table.h, the header
# lib/crc32.c includes, as the kernel's build does. The generator is built
# by the host gcc for every compiler's row, so the table is the same for
# all of them; only lib/crc32.c itself is compiled by each compiler.
# Written from how the kernel's build runs the generator, not from its
# code: nothing was copied from a GPL source.
set -euo pipefail
root=$1 gen=$2
work=$(mktemp -d "$gen/.work.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work/lib" "$work/include/linux" "$work/include/generated"
cp -- "$root/lib/gen_crc32table.c" "$root/lib/crc32defs.h" "$work/lib/"
cp -- "$root/include/linux/crc32poly.h" "$work/include/linux/"
# The kernel configuration the generator reads (it includes
# include/generated/autoconf.h): a 64-bit kernel with crc32's default
# table layout, the configuration the units are compiled with (CONFIG_64BIT
# in programs.toml's defs).
printf '#define CONFIG_64BIT 1\n' > "$work/include/generated/autoconf.h"
"${CC:-gcc}" -std=gnu17 -O1 -o "$work/gen_crc32table" "$work/lib/gen_crc32table.c"
"$work/gen_crc32table" > "$gen/crc32table.h"
