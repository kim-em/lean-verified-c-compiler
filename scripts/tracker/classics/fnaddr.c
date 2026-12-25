/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/fnaddr.c: absolute values through a pointer
 * to the C library's labs (software tracker, docs/TRACKER.md).
 *
 * The got demo: built with -fPIC, its only obstacle is the address of
 * labs, a function of the shared C library, which the units only
 * declare. lean-cc refuses that address in a PIC compile
 * ([driver.fn-addr-pic]); in a PIE link ld cannot resolve a PC-relative
 * reference to it, and a non-PIE link refuses it
 * ([driver.fn-addr-nopie]). Taking it through the GOT, as GCC does
 * (issue #859), lifts all three. The call through the pointer goes to a
 * static function, so nothing else depends on the code model. It prints
 * with putchar.
 */
#include <stdio.h>
#include <stdlib.h>

static long apply(long (*f)(long), long x) { return f(x); }

static void print_long(long v) {
  if (v >= 10)
    print_long(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  long (*f)(long) = labs;
  long x, sum = 0;
  for (x = -1000; x <= 1000; x += 7)
    sum += apply(f, x);
  print_long(sum);
  putchar('\n');
  return 0;
}
