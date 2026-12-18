/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/gauss.c: the powers of 1 + i, found real or
 * imaginary integers by comparing them with the integers (software
 * tracker, docs/TRACKER.md).
 *
 * The complex demo: its only construct outside lean-cc's intake is
 * double _Complex arithmetic and comparison (C17 6.2.5p11, 7.3), so it
 * needs no other unblocker. It never reads a real or imaginary part as a
 * double, and prints with putchar.
 */
#include <complex.h>
#include <stdio.h>

static void print_int(int v) {
  if (v < 0) {
    putchar('-');
    v = -v;
  }
  if (v >= 10)
    print_int(v / 10);
  putchar('0' + v % 10);
}

int main(void) {
  double complex u = 1 + I, p = 1;
  int k, m;
  for (k = 0; k <= 16; k++) {
    for (m = -300; m <= 300; m++) {
      if (p == m) {
        print_int(k);
        putchar(' ');
        print_int(m);
        putchar('\n');
      } else if (p == m * I) {
        print_int(k);
        putchar(' ');
        print_int(m);
        putchar('i');
        putchar('\n');
      }
    }
    p = p * u;
  }
  return 0;
}
