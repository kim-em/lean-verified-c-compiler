/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/fib.c: recursive Fibonacci numbers, printed
 * digit by digit with putchar (software tracker, docs/TRACKER.md).
 */
#include <stdio.h>

/* The largest n printed; the tracker sets it (programs.toml) so that a
   run lasts long enough to time. */
#ifndef FIB_MAX
#define FIB_MAX 25
#endif
/* fib(46) is the largest that fits a 32-bit int (C17 6.5p5). Checked as
   the C constant expression the loop uses, not with #if, where signed
   and unsigned integers act as intmax_t and uintmax_t (C17 6.10.1p4). */
/* Evaluated once, into an int constant, so the check and the loop see the
   same value (an override using __LINE__ expands differently at each use). */
/* The enumerator must equal the value it was given, so a wide override that
   would narrow to int (GNU C may truncate it, C17 6.7.2.2p2) is refused;
   on one line, so __LINE__ is the same throughout. */
enum { fib_max = (FIB_MAX) }; _Static_assert((FIB_MAX) == fib_max && fib_max >= 0 && fib_max <= 46, "FIB_MAX must be between 0 and 46");

static int fib(int n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }

static void print_uint(unsigned v) {
  if (v >= 10)
    print_uint(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  int i;
  for (i = 0; i <= fib_max; i++) {
    print_uint((unsigned)fib(i));
    putchar('\n');
  }
  return 0;
}
