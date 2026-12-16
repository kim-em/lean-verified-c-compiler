/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Compiled by lean-cc and run (tests/regalloc-corpus.sh; SSA.md section
   3.2): `int a[100] = {1};` zeroes the rest of the array in a loop whose
   counter is a temporary updated on the back edge, so SSA construction
   gives the loop's head a block parameter for it. agg(0) is 5 + 0 + 5,
   agg(99) is 1 + 5 + 5 and agg(50) is 1 + 0 + 5. The driver,
   host/agg-main.c, prints the results. */
int agg(int k) {
  int a[100] = {1};
  a[k] = 5;
  return a[0] + a[99] + a[k];
}
