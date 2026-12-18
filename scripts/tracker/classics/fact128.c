/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/fact128.c: the factorials up to 34!, exactly,
 * in GCC's 128-bit integers (software tracker, docs/TRACKER.md).
 *
 * The unsupported demo: its only construct outside lean-cc's intake is
 * unsigned __int128, outside the intake's integer kinds (the
 * unsupported unblocker: no plan to admit it), so it needs no other unblocker. It prints with
 * putchar.
 */
#include <stdio.h>

static void print_u128(unsigned __int128 v) {
  if (v >= 10)
    print_u128(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  unsigned __int128 f = 1;
  int n;
  for (n = 1; n <= 34; n++) {
    f *= (unsigned)n;
    print_u128(f);
    putchar('\n');
  }
  return 0;
}
