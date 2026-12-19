/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/pascal.c: rows of Pascal's triangle modulo a
 * prime, each row in a variable-length array sized by its index
 * (software tracker, docs/TRACKER.md).
 *
 * The vla demo: its only construct outside lean-cc's intake is a
 * variable-length array (C17 6.7.6.2p4), so it needs no other unblocker.
 * It prints with putchar.
 */
#include <stdio.h>

#define P 1000003u

static unsigned row_sum(int n) {
  unsigned r[n + 1];
  unsigned s = 0;
  int i, k;
  for (i = 0; i <= n; i++) {
    r[i] = 1;
    for (k = i - 1; k > 0; k--)
      r[k] = (r[k] + r[k - 1]) % P;
  }
  for (i = 0; i <= n; i++)
    s = (s + r[i] * (unsigned)(i + 1)) % P;
  return s;
}

static void print_uint(unsigned v) {
  if (v >= 10)
    print_uint(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  int n;
  for (n = 0; n <= 600; n += 50) {
    print_uint(row_sum(n));
    putchar(n == 600 ? '\n' : ' ');
  }
  return 0;
}
