/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Driver for zero-agg.c (tests/regalloc-corpus.sh): calls agg(-1),
   agg(0), agg(99), agg(50) and agg(1) in that order (separate
   statements, so the order is fixed) and prints the results, expected
   0 10 11 6 6. agg(-1) leaves every byte of the next call's array nonzero. */
#include <stdio.h>
int agg(int);
int main(void) {
  int rd = agg(-1);
  int r0 = agg(0);
  int r1 = agg(99);
  int r2 = agg(50);
  int r3 = agg(1);
  printf("%d %d %d %d %d\n", rd, r0, r1, r2, r3);
  return 0;
}
