#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) the lean-verified-c-compiler contributors
#
# bench/run.sh --cc <compiler> [compiler flags...] [options]
#   Build, run and check every benchmark workload with one compiler and one
#   set of flags, and write a JSON results file. See docs/BENCHMARKS.md and
#   `bench/run.sh --cc gcc --help`. Run bench/fetch.sh first.
#
# Examples:
#   bench/run.sh --cc gcc -O1 --out bench/results/gcc-O1.json
#   bench/run.sh --cc gcc -O0
#   bench/run.sh --cc gcc -Os --size-only
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
"$here/fetch.sh" --verify-only >/dev/null || {
  echo "run.sh: benchmark inputs missing or corrupt; run bench/fetch.sh" >&2; exit 1; }
exec python3 -I "$here/run.py" "$@"
