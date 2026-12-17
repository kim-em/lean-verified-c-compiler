/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/collatz.c: Collatz stopping times, printed
 * with printf (software tracker, docs/TRACKER.md).
 *
 * The varargs-calls demo: its only construct outside lean-cc's intake is
 * the call of a variadic function (printf). Its format strings are char
 * arrays with brace-enclosed initialisers, not string literals, so it does
 * not also need the strings or string-init unblockers.
 */
#include <stdio.h>

#define LIMIT 100000

/* The steps of the Collatz map from n to 1. Every start below LIMIT
   stays below 2^40 on the way (the largest value reached from a start
   below 10^5 is about 1.6 * 10^10), so an unsigned long of 64 bits does
   not wrap; the program targets x86-64, where unsigned long has 64. */
static int steps(unsigned long n) {
  int k = 0;
  while (n != 1) {
    n = (n % 2 == 0) ? n / 2 : 3 * n + 1;
    k++;
  }
  return k;
}

int main(void) {
  /* "%6lu %4d\n" and "longest below %lu: %lu (%d steps)\n" */
  char row[] = {'%', '6', 'l', 'u', ' ', '%', '4', 'd', '\n', 0};
  char best_fmt[] = {'l', 'o', 'n', 'g', 'e', 's', 't', ' ', 'b', 'e',
                     'l', 'o', 'w', ' ', '%', 'l', 'u', ':', ' ', '%',
                     'l', 'u', ' ', '(', '%', 'd', ' ', 's', 't', 'e',
                     'p', 's', ')', '\n', 0};
  unsigned long n, best = 1;
  int best_steps = 0;
  for (n = 1; n < LIMIT; n++) {
    int k = steps(n);
    if (k > best_steps) {
      best_steps = k;
      best = n;
      printf(row, n, k);
    }
  }
  printf(best_fmt, (unsigned long)LIMIT, best, best_steps);
  return 0;
}
