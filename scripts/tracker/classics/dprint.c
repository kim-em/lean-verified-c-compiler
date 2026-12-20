/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/dprint.c: a table of the first eight powers
 * of 1.5, printed with printf's %f (software tracker, docs/TRACKER.md).
 *
 * The floats demo: its only construct outside lean-cc's intake is a
 * floating one the slice still refuses, the double it passes as a
 * trailing argument of printf (#868). It replaced dnorm.c when #870 took
 * qualified floating types and dnorm.c compiled.
 *
 * Every power of 1.5 up to the seventh is exact in binary64 (C17
 * 6.2.5p10, F.2), and each has at most seven fractional digits, so %.7f
 * prints it exactly (C17 7.21.6.1p8) and the output is the same at every
 * optimisation level and with every compiler that evaluates as
 * docs/PROFILE.md's floating-point dialect does.
 */
#include <stdio.h>

int main(void) {
  double x = 1.0;
  for (int i = 0; i < 8; i++) {
    printf("%d %.7f\n", i, x);
    x = x * 1.5;
  }
  return 0;
}
