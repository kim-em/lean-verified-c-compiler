/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Driver for zero-agg.c (tests/regalloc-corpus.sh): prints agg(0),
   agg(99) and agg(50), expected 10 11 6. */
#include <stdio.h>
int agg(int);
int main(void) {
  printf("%d %d %d\n", agg(0), agg(99), agg(50));
  return 0;
}
