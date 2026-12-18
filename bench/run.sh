#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
#
# bench/run.sh --cc <compiler> [compiler flags...] [options]
#   Build, run and check every benchmark workload with one compiler and one
#   set of flags, and write a JSON results file. See docs/BENCHMARKS.md and
#   `bench/run.sh --cc gcc --help`. Run bench/fetch.sh first.
#
# Examples:
#   bench/run.sh --cc gcc14-gcc -O1 --out bench/results/gcc-O1.json
#   bench/run.sh --cc gcc14-gcc -O0
#   bench/run.sh --cc gcc14-gcc -Os --size-only
#   bench/run.sh --cc clang-20 --no-default-config -O1 --out bench/results/clang-O1.json
set -euo pipefail
#
# run.py verifies, before building anything, exactly the tests/MANIFEST
# records whose cached files the selected workloads and the compile-time
# experiment use (bench/fetch.sh --verify-only --kind=bench <records>),
# and refuses unless each is of kind "bench" and verifies.
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
exec python3 -I "$here/run.py" "$@"
