/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/times.c: the times table up to 9, a row of
 * seven products per printf call (software tracker, docs/TRACKER.md).
 *
 * The varargs-calls demo: lean-cc compiles direct calls of variadic
 * functions that pass at most six integer or pointer arguments, all in
 * registers; this one passes
 * nine (the format, the row's number and seven products), which needs
 * arguments on the stack (slice.call), so it needs no other unblocker. Its format is a
 * char array initialised by a string literal, which the intake accepts.
 */
#include <stdio.h>

int main(void) {
  char row[] = "%2d: %3d %3d %3d %3d %3d %3d %3d\n";
  int i;
  for (i = 1; i <= 9; i++)
    printf(row, i, i, 2 * i, 3 * i, 4 * i, 5 * i, 6 * i, 7 * i);
  return 0;
}
