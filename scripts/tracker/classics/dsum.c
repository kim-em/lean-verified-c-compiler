/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/dsum.c: the mean of eight samples held in an
 * array of double, printed in hundredths with putchar (software tracker,
 * docs/TRACKER.md).
 *
 * The floats demo: its only constructs outside lean-cc's intake are
 * floating ones the slice still refuses, an array of double and the
 * pointer to double its subscript takes (#869). It replaced mandel.c
 * when #692's S3b took double scalars and mandel.c compiled. No string
 * literal is used and no variadic function is called.
 *
 * Every sample, every partial sum and the mean are exact in binary64
 * (C17 6.2.5p10, F.2), so the output is the same at every optimisation
 * level and with every compiler that evaluates as docs/PROFILE.md's
 * floating-point dialect does: the sum is 30.75, the mean 3.84375, and
 * (int)(3.84375 * 100.0) is 384 (C17 6.3.1.4p1: truncation toward zero).
 */
#include <stdio.h>

static double samples[8] = {0.5, 1.25, 2.0, 3.5, 4.75, 5.0, 6.25, 7.5};

static double mean(void) {
  double s = 0.0;
  for (int i = 0; i < 8; i++) s += samples[i];
  return s / 8.0;
}

int main(void) {
  int m = (int)(mean() * 100.0);
  putchar('0' + m / 100 % 10);
  putchar('0' + m / 10 % 10);
  putchar('0' + m % 10);
  putchar('\n');
  return 0;
}
