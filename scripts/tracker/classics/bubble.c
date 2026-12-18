/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/bubble.c: bubble sort written with a backward
 * goto, the way it was before structured loops (software tracker,
 * docs/TRACKER.md).
 *
 * The jumps demo: its only construct outside lean-cc's intake is a goto
 * that jumps back, within the block that contains them, over the
 * declaration of an object without an initialiser (C17 6.8p3, 6.8.6.1), so it needs no other unblocker. It
 * prints with putchar.
 */
#include <stdio.h>

#define N 400
static int a[N];

static void bubble(int n) {
  {
  again:;
    int i, swapped;
    swapped = 0;
    for (i = 1; i < n; i++) {
      if (a[i - 1] > a[i]) {
        int t = a[i - 1];
        a[i - 1] = a[i];
        a[i] = t;
        swapped = 1;
      }
    }
    if (swapped)
      goto again;
  }
}

static void print_uint(unsigned long v) {
  if (v >= 10)
    print_uint(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  unsigned long seed = 1, sum = 0;
  int i;
  for (i = 0; i < N; i++) {
    seed = (seed * 69069UL + 1UL) & 0xffffffffUL;
    a[i] = (int)(seed >> 20);
  }
  bubble(N);
  for (i = 0; i < N; i++) {
    if (i > 0 && a[i - 1] > a[i])
      return 1;
    sum = (sum * 31u + (unsigned long)a[i]) & 0xffffffffUL;
  }
  for (i = 0; i < N; i += 40) {
    print_uint((unsigned long)a[i]);
    putchar(' ');
  }
  print_uint(sum);
  putchar('\n');
  return 0;
}
