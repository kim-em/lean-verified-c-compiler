/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/dnorm.c: the squared length of a vector of
 * doubles, read through a pointer to const double, printed in hundredths
 * with putchar (software tracker, docs/TRACKER.md).
 *
 * The floats demo from #869, which took arrays of double and pointers to
 * them and let dsum.c compile, until #870 took qualified floating types,
 * so the pointer to const double its function takes; dprint.c replaced
 * it. No string literal is used and no variadic function is called.
 *
 * Every square and partial sum is exact in binary64 (C17 6.2.5p10,
 * F.2), so the output is the same at every optimisation level and with
 * every compiler that evaluates as docs/PROFILE.md's floating-point
 * dialect does: the sum is 33.125, and (int)(33.125 * 100.0) is 3312
 * (C17 6.3.1.4p1: truncation toward zero).
 */
#include <stdio.h>

static double v[6] = {0.5, -1.5, 2.0, 3.25, -4.0, 0.25};

static double norm2(const double *p, int n) {
  double s = 0.0;
  for (int i = 0; i < n; i++) s += p[i] * p[i];
  return s;
}

int main(void) {
#ifdef DNORM_REPEAT
  /* bench/run.py's bench-sized build: DNORM_REPEAT repetitions. */
  for (long rep = 0; rep < DNORM_REPEAT; rep++) {
#endif
  int m = (int)(norm2(v, 6) * 100.0);
  putchar('0' + m / 1000 % 10);
  putchar('0' + m / 100 % 10);
  putchar('0' + m / 10 % 10);
  putchar('0' + m % 10);
  putchar('\n');
#ifdef DNORM_REPEAT
  }
#endif
  return 0;
}
