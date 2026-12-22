/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/visit.c: a callback applied to each element of
 * an array of structures (software tracker, docs/TRACKER.md).
 *
 * The fn-ptr demo until fn-ptr F3b-ii, which admits its pointer to a
 * function taking a pointer to a structure; lean-cc compiles it since
 * (the fn-ptr demo is sentinel.c).
 */
#include <stdio.h>

struct point { int x, y; };

static void shift(struct point *p) { p->x += 1; p->y -= 1; }
static void scale(struct point *p) { p->x *= 2; p->y *= 3; }

static void each(struct point *ps, int n, void (*f)(struct point *)) {
  int i;
  for (i = 0; i < n; i++)
    f(&ps[i]);
}

static struct point ps[3] = {{1, 2}, {3, 4}, {5, 6}};

int main(void) {
  int i;
  each(ps, 3, shift);
  each(ps, 3, scale);
  for (i = 0; i < 3; i++)
    printf("%d %d\n", ps[i].x, ps[i].y);
  return 0;
}
