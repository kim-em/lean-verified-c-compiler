/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Driver for cond-ptr.c (tests/regalloc-corpus.sh): prints sel(1) and
   sel(0), expected 42 and 41. */
#include <stdio.h>
int sel(int);
int main(void) {
  printf("%d %d\n", sel(1), sel(0));
  return 0;
}
