#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
#
# bench/micro/measure.sh [--cc LEAN-CC] [--base-cc LEAN-CC] [--levels L,...]
#                        [--reps N] [--timeout SECS] [--build-timeout SECS]
#                        [--out FILE] [PROGRAM...]
# The micro suite (docs/design/OPT.md, section 4.1): see measure.py.
set -euo pipefail
# The script's own directory, physically (`cd -P`, `pwd -P`), as the
# kernel resolved the path it ran: a logical `..` after a symlink could
# name another checkout's directory.
here=$(CDPATH='' cd -P -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
exec python3 -I "$here/measure.py" "$@"
