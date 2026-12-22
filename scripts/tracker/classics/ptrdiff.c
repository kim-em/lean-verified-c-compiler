/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/ptrdiff.c: the index of each value's first
 * occurrence in a table, found by a pointer scan and reported as the
 * distance from the table's start (software tracker, docs/TRACKER.md).
 *
 * It subtracts two pointers into, or one past, the same array (C17
 * 6.5.6p8-p9; a value not found gives the one-past pointer, distance 12,
 * printed as -1), which lean-cc's intake now takes; it was the ptr-diff
 * demo until then. It prints with putchar.
 */
#include <stdio.h>

static int table[12] = {3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8};

static int *find(int *p, int *end, int v) {
  while (p != end && *p != v)
    p++;
  return p;
}

static void print_long(long v) {
  if (v < 0) {
    putchar('-');
    v = -v;
  }
  if (v >= 10)
    print_long(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  int *end = table + 12;
  int v;
#ifdef PTRDIFF_REPEAT
  /* bench/run.py's bench-sized build: PTRDIFF_REPEAT repetitions. */
  for (long rep = 0; rep < PTRDIFF_REPEAT; rep++) {
#endif
  for (v = 0; v < 10; v++) {
    long at = find(table, end, v) - table;
    putchar('0' + v);
    putchar(' ');
    print_long(at == 12 ? -1 : at);
    putchar('\n');
  }
#ifdef PTRDIFF_REPEAT
  }
#endif
  return 0;
}
