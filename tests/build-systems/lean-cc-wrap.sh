#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
#
# The compiler the build-system harness gives the build tools as CC
# (tests/build-systems/run.sh): it runs lean-cc ($LEANCC_REAL) with its
# arguments, unchanged, and records the invocation in a new file of the
# directory $LEANCC_INVOCATIONS: REC.args (the arguments, NUL-separated),
# REC.cwd (the working directory, against which -o is read), REC.err (lean-cc's standard error, which is then passed on) and REC.rc
# (its exit status, written last: a record without one was killed). So
# the harness judges every invocation by its own exit status and
# diagnostics, not by a build log in which one job's expected rejection
# could hide another's crash (PR 50's first review).
set -u
rec=$(mktemp "$LEANCC_INVOCATIONS/inv.XXXXXXXX") || exit 99
printf '%s\0' "$@" > "$rec.args"
pwd -P > "$rec.cwd"
"$LEANCC_REAL" "$@" 2> "$rec.err"
rc=$?
cat "$rec.err" >&2
printf '%s\n' "$rc" > "$rec.rc"
exit "$rc"
