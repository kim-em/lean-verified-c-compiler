/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/fwdcall.c: Fibonacci numbers and their digit
 * sums, with old-style forward declarations, without a prototype, of
 * functions defined later in prototype form (software tracker,
 * docs/TRACKER.md).
 *
 * The functions demo: its only construct outside lean-cc's intake is
 * the calls through 'T f();' declarations of functions whose definitions
 * give a prototype (C17 6.5.2.2p6: defined, the promoted arguments
 * compatible with the parameters; the intake keeps calls without a
 * prototype to definitions without one), so it needs no other
 * unblocker. It prints with putchar. scripts/tracker/classics/powkr.c,
 * the former demo, compiles since external old-style definitions are
 * admitted.
 */
#include <stdio.h>

unsigned long fib();
unsigned long digitsum();
void print_ulong();

int main(void) {
  unsigned long n;
  for (n = 1; n <= 30; n++) {
    print_ulong(fib(n));
    putchar(' ');
    print_ulong(digitsum(fib(n)));
    putchar('\n');
  }
  return 0;
}

unsigned long fib(unsigned long n) {
  unsigned long a = 0, b = 1, t;
  while (n-- > 0) {
    t = a + b;
    a = b;
    b = t;
  }
  return a;
}

unsigned long digitsum(unsigned long v) {
  unsigned long s = 0;
  while (v != 0) {
    s += v % 10;
    v /= 10;
  }
  return s;
}

void print_ulong(unsigned long v) {
  if (v >= 10)
    print_ulong(v / 10);
  putchar('0' + (int)(v % 10));
}
