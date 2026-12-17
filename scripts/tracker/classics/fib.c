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
/* fib(46) is the largest that fits a long of the minimum width, 32 bits
   (C17 5.2.4.2.1; an int may have only 16, too few from fib(24) on), so
   the numbers are computed and printed as longs (C17 6.5p5).
   The override is checked as a C constant expression in its own (possibly
   wider) type, before it becomes the int enumerator the program uses: not
   with #if, where signed and unsigned integers act as intmax_t and
   uintmax_t (C17 6.10.1p4), and not after the enumerator's conversion,
   which GNU C may narrow (C17 6.7.2.2p2). IN_RANGE's argument is
   macro-replaced once, before substitution (C17 6.10.3.1), so every use
   of X sees the same tokens, even for __LINE__ or __COUNTER__. The result
   is an int (the cast is of a value in range), so the sentinel -1 is not
   converted to an unsigned type (C17 6.5.15p5). `(x) & 0` makes a
   floating override (1.75) a constraint violation (C17 6.5.10p2), rather
   than one GNU C folds and truncates. */
#define IN_RANGE(x, lo, hi) (((x) & 0) == 0 && (x) >= (lo) && (x) <= (hi) ? (int)(x) : -1)
enum { fib_max = IN_RANGE(FIB_MAX, 0, 46) };
_Static_assert(fib_max >= 0, "FIB_MAX must be between 0 and 46");

static long fib(int n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }

static void print_ulong(unsigned long v) {
  if (v >= 10)
    print_ulong(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  int i;
  for (i = 0; i <= fib_max; i++) {
    print_ulong((unsigned long)fib(i));
    putchar('\n');
  }
  return 0;
}
