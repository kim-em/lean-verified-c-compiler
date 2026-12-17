/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Driver for cond-conv.c (tests/regalloc-corpus.sh): prints whether
   conv(1) is ULONG_MAX, and conv(0), expected 1 4294967299. */
#include <limits.h>
#include <stdio.h>
unsigned long conv(int);
int main(void) {
  printf("%d %lu\n", conv(1) == ULONG_MAX, conv(0));
  return 0;
}
