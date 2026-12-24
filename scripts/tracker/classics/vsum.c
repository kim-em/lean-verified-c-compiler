/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/vsum.c: sums of a variadic count of
 * integers, read by va_arg (software tracker, docs/TRACKER.md).
 *
 * The varargs-defs demo until varargs-defs PR 2 admitted va_arg, which
 * lean-cc now compiles; vpoints.c (a va_arg of a structure pointer) is
 * the demo now.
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
