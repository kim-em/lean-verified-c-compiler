/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/kadane.c: Kadane's maximum-subarray algorithm,
 * with the Linux kernel's style of max macro, a statement expression that
 * evaluates each argument once (software tracker, docs/TRACKER.md).
 *
 * The gnu-ext demo: its only construct outside lean-cc's intake is GNU
 * statement expressions ({ ... }) with __typeof__, so it needs no other
 * unblocker. It prints with putchar.
 */
#include <stdio.h>

#define max(a, b) ({ __typeof__(a) _a = (a); __typeof__(b) _b = (b); _a > _b ? _a : _b; })

#define N 10000
static long v[N];

static long best_sum(int n) {
  long here = 0, best = 0;
  int i;
  for (i = 0; i < n; i++) {
    here = max(here + v[i], 0L);
    best = max(best, here);
  }
  return best;
}

static void print_long(long x) {
  if (x >= 10)
    print_long(x / 10);
  putchar('0' + (int)(x % 10));
}

int main(void) {
  unsigned long seed = 42;
  int i, k;
  for (k = 1; k <= 5; k++) {
    for (i = 0; i < N; i++) {
      seed = (seed * 6364136223846793005UL + 1442695040888963407UL);
      v[i] = (long)(seed >> 54) - 512 + k * 20;
    }
    print_long(best_sum(N));
    putchar('\n');
  }
  return 0;
}
