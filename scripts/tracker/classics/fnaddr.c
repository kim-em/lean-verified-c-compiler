/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/fnaddr.c: absolute values through a pointer
 * to the C library's labs (software tracker, docs/TRACKER.md).
 *
 * The got demo: built with -fPIC, its only obstacle is the address of
 * labs, a function of the shared C library, which the unit only
 * declares. lean-cc refuses that address in a PIC compile
 * ([driver.fn-addr-pic]). A compile that passes the PIC guard (-fPIE,
 * say) meets the link's: in a PIE link ld cannot resolve the PC-relative
 * reference to labs, and a non-PIE link refuses it
 * ([driver.fn-addr-nopie]). GCC, when it emits the address (at -O0;
 * at -O1 it folds the call through the pointer away), loads it through
 * the GOT, and doing the same (issue #859) lifts all three. main calls
 * the static apply directly; apply's call through the pointer reaches
 * labs, and that call and the address are all that depend on the code
 * model. It prints with putchar.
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
