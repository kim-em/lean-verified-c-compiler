/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/bufsize.c: a bounded string copy that asks
 * the compiler how large its destination is, as _FORTIFY_SOURCE does
 * (software tracker, docs/TRACKER.md).
 *
 * The builtins demo: its only construct outside lean-cc's intake is
 * __builtin_object_size (a GCC builtin), so it needs no other unblocker.
 * It prints with puts and putchar.
 */
#include <stdio.h>

static char small[6];
static char large[40];
static const char word[] = "verification";

/* Copies src into dst (cap, its size, at least 1), stopping one short of cap (and of src's end),
   and returns the length copied. */
static unsigned long copy(char *dst, unsigned long cap, const char *src) {
  unsigned long n = 0;
  while (n + 1 < cap && src[n] != 0) {
    dst[n] = src[n];
    n++;
  }
  dst[n] = 0;
  return n;
}

int main(void) {
  unsigned long a = copy(small, __builtin_object_size(small, 0), word);
  unsigned long b = copy(large, __builtin_object_size(large, 0), word);
  puts(small);
  puts(large);
  putchar('0' + (int)a);
  putchar(' ');
  putchar('0' + (int)(b / 10));
  putchar('0' + (int)(b % 10));
  putchar('\n');
  return 0;
}
