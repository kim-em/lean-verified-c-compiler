/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/dot.c: integer dot products, the inner loop
 * marked by a pragma for unrolling, as hand-tuned kernels do (whether it
 * is unrolled is the implementation's choice) (software tracker,
 * docs/TRACKER.md).
 *
 * The pragma demo: its only construct outside lean-cc's intake is
 * #pragma GCC unroll inside a function body (C17 6.10.6 leaves its
 * meaning to the implementation), so it needs no other unblocker. It
 * prints with putchar.
 */
#include <stdio.h>

#define N 1024
static long x[N], y[N];

static long dot(int n) {
  long s = 0;
  int i;
#pragma GCC unroll 4
  for (i = 0; i < n; i++)
    s += x[i] * y[i];
  return s;
}

static void print_long(long v) {
  if (v < 0) {
    putchar('-');
    v = -v;
  }
  if (v >= 10)
    print_long(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  long total = 0;
  int i, r;
  for (i = 0; i < N; i++) {
    x[i] = i % 17 - 8;
    y[i] = (i * 7) % 13 - 6;
  }
  print_long(dot(N));
  putchar('\n');
  for (r = 0; r < 2000; r++) {
    x[r % N] += 1;
    total += dot(N);
  }
  print_long(total);
  putchar('\n');
  return 0;
}
