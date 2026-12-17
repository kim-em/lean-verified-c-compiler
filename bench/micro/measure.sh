#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
#
# bench/micro/measure.sh [--cc LEAN-CC] [--base-cc LEAN-CC] [--levels L,...]
#                        [--reps N] [--timeout SECS] [--build-timeout SECS]
#                        [--out FILE] [PROGRAM...]
# The micro suite (docs/design/OPT.md, section 4.1): see measure.py.
set -euo pipefail
# The script's own directory, physically: the script's path with every
# symlink resolved (`readlink -f`), the script itself included (a
# symlink to it elsewhere), as the kernel resolved it; a logical `..`
# after a symlink could name another checkout's directory.
here=$(dirname -- "$(readlink -f -- "${BASH_SOURCE[0]}")")
exec python3 -I "$here/measure.py" "$@"
