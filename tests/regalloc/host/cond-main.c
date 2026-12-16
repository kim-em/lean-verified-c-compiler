/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Driver for cond-div.c (tests/regalloc-corpus.sh): prints pick(0) and
   pick(5), expected 42 and 20. */
#include <stdio.h>
int pick(int);
int main(void) {
  printf("%d %d\n", pick(0), pick(5));
  return 0;
}
