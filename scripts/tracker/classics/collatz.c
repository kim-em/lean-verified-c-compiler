/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/collatz.c: Collatz total stopping-time records
 * (each start above 1 whose steps to reach 1 beat every smaller start's;
 * 1 itself takes none), then the overall longest, printed with printf
 * (software tracker, docs/TRACKER.md).
 *
 * The varargs-calls demo: its only construct outside lean-cc's intake is
 * the call of a variadic function (printf). Its format strings are char
 * arrays with brace-enclosed initialisers, not string literals, so it does
 * not also need the strings or string-init unblockers.
 */
#include <stdio.h>

#define LIMIT 100000

/* The steps of the Collatz map from n to 1, for 1 <= n < LIMIT (the only
   starts main passes; from 0, or from a start where 3n + 1 wraps, it
   might never stop). The largest value reached from such a start is
   1,570,824,736 (from 77671), below 2^32 - 1, the least ULONG_MAX
   allows (C17 5.2.4.2.1), so no step wraps. */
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
