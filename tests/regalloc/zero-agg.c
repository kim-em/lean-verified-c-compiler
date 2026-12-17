/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Compiled by lean-cc and run (tests/regalloc-corpus.sh; SSA.md section
   3.2): `int a[100] = {1};` zeroes the rest of the array in a loop whose
   counter is a temporary updated on the back edge, so SSA construction
   gives the loop's head a block parameter for it. Every element the
   initialiser omits must be zero (C17 6.7.9p21), so before writing a[k]
   agg counts the nonzero ones among a[1] to a[99] (`bad`, expected 0).
   The driver, host/agg-main.c, calls it in sequence, so each call after
   the first reuses a stack frame the previous one wrote into (a[50] by
   agg(50), read as an omitted element by agg(1)). agg(0) is 5 + 0 + 5,
   agg(99) is 1 + 5 + 5, agg(50) is 1 + 0 + 5 and agg(1) is 1 + 0 + 5. */
int agg(int k) {
  int a[100] = {1};
  int bad = 0;
  for (int i = 1; i < 100; i++)
    if (a[i] != 0) bad++;
  a[k] = 5;
  return 1000 * bad + a[0] + a[99] + a[k];
}
