#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
#
# bench/micro/measure.sh [--cc LEAN-CC] [--base-cc LEAN-CC] [--levels L,...]
#                        [--reps N] [--timeout SECS] [--build-timeout SECS]
#                        [--out FILE] [PROGRAM...]
# The micro suite (docs/design/OPT.md, section 4.1): see measure.py.
set -euo pipefail
here=$(CDPATH='' cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
exec python3 -I "$here/measure.py" "$@"
