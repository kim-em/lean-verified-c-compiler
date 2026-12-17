/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Driver for cond-ptr.c (tests/regalloc-corpus.sh): prints sel(1),
   sel(0), nul(1) and nul(0), expected 42 41 7 -1. */
#include <stdio.h>
int sel(int);
int nul(int);
int main(void) {
  printf("%d %d %d %d\n", sel(1), sel(0), nul(1), nul(0));
  return 0;
}
