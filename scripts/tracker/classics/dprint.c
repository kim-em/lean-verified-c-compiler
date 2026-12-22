/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/dprint.c: a table of the first eight powers
 * of 1.5, printed with printf's %f (software tracker, docs/TRACKER.md).
 *
 * The floats demo from #870 until #868 took the double it passes as a
 * trailing argument of printf; dfold.c replaced it then.
 *
 * Every power of 1.5 up to the seventh is exact in binary64 (C17
 * 6.2.5p10, F.2), and each has at most seven fractional digits, so %.7f
 * prints it exactly (C17 7.21.6.1p8) and the output is the same at every
 * optimisation level and with every compiler that evaluates as
 * docs/PROFILE.md's floating-point dialect does.
 */
#include <stdio.h>

int main(void) {
#ifdef DPRINT_REPEAT
  /* bench/run.py's bench-sized build: DPRINT_REPEAT repetitions. */
  for (long rep = 0; rep < DPRINT_REPEAT; rep++) {
#endif
  double x = 1.0;
  for (int i = 0; i < 8; i++) {
    printf("%d %.7f\n", i, x);
    x = x * 1.5;
  }
#ifdef DPRINT_REPEAT
  }
#endif
  return 0;
}
