/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/sieve.c: the sieve of Eratosthenes over a
 * global array (software tracker, docs/TRACKER.md).
 */
#include <stdio.h>

/* bench/run.py's bench-sized build sets SIEVE_N (docs/BENCHMARKS.md,
   *Classics*); without it, this is the tracker's program. */
#ifndef SIEVE_N
#define SIEVE_N 100000
#endif
#define N SIEVE_N
static char composite[N + 1];

int main(void) {
  int i, j, count = 0;
  for (i = 2; i <= N; i++) {
    if (composite[i])
      continue;
    count++;
    for (j = 2 * i; j <= N; j += i)
      composite[j] = 1;
  }
  printf("%d primes up to %d\n", count, N);
  return 0;
}
