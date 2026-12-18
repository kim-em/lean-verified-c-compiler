/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/ptrdiff.c: the index of each value's first
 * occurrence in a table, found by a pointer scan and reported as the
 * distance from the table's start (software tracker, docs/TRACKER.md).
 *
 * The ptr-diff demo: its only construct outside lean-cc's intake is the
 * subtraction of two pointers into, or one past, the same array (C17
 * 6.5.6p8-p9; a value not found gives the one-past pointer, distance 12,
 * printed as -1), so it needs no other unblocker. It prints with putchar.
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
  for (v = 0; v < 10; v++) {
    long at = find(table, end, v) - table;
    putchar('0' + v);
    putchar(' ');
    print_long(at == 12 ? -1 : at);
    putchar('\n');
  }
  return 0;
}
