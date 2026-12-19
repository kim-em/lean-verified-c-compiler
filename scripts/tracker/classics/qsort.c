/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/qsort.c: sorting with the C library's qsort and
 * a comparison callback (software tracker, docs/TRACKER.md).
 *
 * It was the fn-ptr demo: since fn-ptr F3a, its only construct outside
 * lean-cc's intake was qsort's function-pointer parameter, which fn-ptr
 * F3b-i admits.
 */
#include <stdio.h>
#include <stdlib.h>

static int cmp(const void *a, const void *b) {
  int x = *(const int *)a, y = *(const int *)b;
  return (x > y) - (x < y);
}

int main(void) {
  static int v[1000];
  unsigned s = 12345;
  int i;
  long sum = 0;
  for (i = 0; i < 1000; i++) {
    s = s * 1103515245u + 12345u;
    v[i] = (int)(s >> 16) % 10000;
  }
  qsort(v, 1000, sizeof v[0], cmp);
  for (i = 0; i < 1000; i++)
    sum += (long)v[i] * i;
  printf("min %d max %d weighted %ld\n", v[0], v[999], sum);
  return 0;
}
