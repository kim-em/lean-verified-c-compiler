/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Compiled by lean-cc and run (tests/regalloc-corpus.sh): a pointer-valued
   conditional (C17 6.5.15p3, both operands pointers to compatible types),
   whose result SSA construction passes to the join as a pointer-typed block
   parameter. The selected object is written through it: sel(1) writes a,
   40 + 2 = 42, and sel(0) writes b, 1 + 40 = 41. In nul the third
   operand (the false arm) is a null pointer constant, converted to the pointer type
   (C17 6.5.15p6) before it reaches the join: nul(1) reads a, 7, and
   nul(0) finds the null pointer, -1. Strict C17; the driver,
   host/condptr-main.c, prints the four results. */
int sel(int d) {
  int a = 1, b = 2;
  int *p = d ? &a : &b;
  *p = 40;
  return a + b;
}

int nul(int d) {
  int a = 7;
  int *p = d ? &a : 0;
  return p ? *p : -1;
}
