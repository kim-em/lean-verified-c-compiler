/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/dfold.c: count the numbers in a table of
 * doubles in which a static NaN marks the missing entries (software
 * tracker, docs/TRACKER.md).
 *
 * The floats demo: its only construct outside lean-cc's intake is a
 * floating one the slice still refuses, a static initialiser that folds
 * 0.0 / 0.0, whose NaN's sign and payload C does not fix (#1036). It
 * replaced dprint.c when #868 took a trailing double of a variadic call
 * and dprint.c compiled.
 *
 * A NaN compares unequal to itself whatever its sign and payload (C17
 * F.9.3), so the count is the same at every optimisation level.
 */
#include <stdio.h>

static const double missing = 0.0 / 0.0;

int main(void) {
  double xs[6] = {1.0, 0.0, 2.5, 0.0, -4.0, 0.0};
  xs[1] = missing;
  xs[3] = missing;
  int n = 0;
  for (int i = 0; i < 6; i++)
    if (xs[i] == xs[i]) n++;
  printf("%d of 6\n", n);
  return 0;
}
