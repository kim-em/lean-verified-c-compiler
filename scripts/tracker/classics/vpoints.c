/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/vpoints.c: the bounding box of a variadic
 * count of points, passed by pointer and read by va_arg (software
 * tracker, docs/TRACKER.md).
 *
 * The varargs-defs demo: varargs-defs PR 3 admits va_copy (vcopy.c,
 * which lean-cc compiles), and this program's only construct outside
 * lean-cc's intake is the va_arg of a pointer to a structure (C17
 * 7.16.1.1), so it needs no other unblocker.
 */
#include <stdarg.h>
#include <stdio.h>

struct pt { int x, y; };

static int span(int n, ...) {
  va_list ap;
  int lo = 0, hi = 0, i;
  va_start(ap, n);
  for (i = 0; i < n; i++) {
    struct pt *p = va_arg(ap, struct pt *);
    if (i == 0 || p->x < lo) lo = p->x;
    if (i == 0 || p->x > hi) hi = p->x;
  }
  va_end(ap);
  return hi - lo;
}

int main(void) {
  struct pt a = {3, 1}, b = {-2, 5}, c = {7, 0};
  printf("%d\n", span(3, &a, &b, &c));
  printf("%d\n", span(1, &b));
  return 0;
}
