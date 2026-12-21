/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/vsum.c: sums of a variadic count of
 * integers, read by va_arg (software tracker, docs/TRACKER.md).
 *
 * The varargs-defs demo: varargs-defs PR 1a admits variadic definitions
 * (trace-va.c, which lean-cc compiles), and its only construct outside
 * lean-cc's intake is the varargs builtins (va_start, va_arg, va_end;
 * C17 7.16.1), so it needs no other unblocker.
 */
#include <stdarg.h>
#include <stdio.h>

static long vsum(int n, ...) {
  va_list ap;
  long s = 0;
  int i;
  va_start(ap, n);
  for (i = 0; i < n; i++)
    s += va_arg(ap, int);
  va_end(ap);
  return s;
}

int main(void) {
  printf("%ld\n", vsum(3, 1, 2, 3));
  printf("%ld\n", vsum(9, 1, 2, 3, 4, 5, 6, 7, 8, 9));
  printf("%ld\n", vsum(0));
  return 0;
}
