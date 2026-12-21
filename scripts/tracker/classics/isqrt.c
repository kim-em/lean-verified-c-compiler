/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/isqrt.c: integer square roots by Newton's
 * method (software tracker, docs/TRACKER.md). Two rows build it: isqrt,
 * as it is, and isqrt-fp, with -fno-omit-frame-pointer as profiling
 * builds are, so that perf can walk the stack.
 *
 * The codegen-settings demo: built as isqrt-fp, its only obstacle is the
 * -fno-omit-frame-pointer option, which the verified backend does not
 * implement yet, so it needs no other unblocker. It prints with putchar.
 * Its inputs stay below ULONG_MAX, where the first estimate (n + 1) / 2
 * would wrap (C17 6.2.5p9).
 */
#include <stdio.h>

static unsigned long isqrt(unsigned long n) {
  unsigned long x = n, y = (n + 1) / 2;
  if (n < 2)
    return n;
  while (y < x) {
    x = y;
    y = (x + n / x) / 2;
  }
  return x;
}

static void print_ulong(unsigned long v) {
  if (v >= 10)
    print_ulong(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  unsigned long n, sum = 0;
  for (n = 1; n <= 1000000000000UL; n *= 10) {
    print_ulong(isqrt(n));
    putchar(n == 1000000000000UL ? '\n' : ' ');
  }
  for (n = 0; n < 1000000; n++)
    sum += isqrt(n);
  print_ulong(sum);
  putchar('\n');
  return 0;
}
