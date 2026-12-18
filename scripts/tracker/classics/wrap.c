/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/wrap.c: a counter API whose void functions
 * forward to one another with return f(), compiled as ISO C17 (-std=c17)
 * (software tracker, docs/TRACKER.md).
 *
 * The return-void-expr demo: its only construct outside lean-cc's intake
 * is return with an expression of type void in a void function, which
 * C17 6.8.6.4p1 forbids and GNU C allows (the GNU dialects elaborate it,
 * so this one is built with -std=c17, where the frontend refuses it), so
 * it needs no other unblocker. It prints with putchar.
 */
#include <stdio.h>

static unsigned long count;

static void add(unsigned long n) { count += n; }
static void bump(void) { return add(1); }
static void bump_by(unsigned long n) { return add(n); }

static void print_ulong(unsigned long v) {
  if (v >= 10)
    print_ulong(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  unsigned long i;
  for (i = 0; i < 1000; i++) {
    bump();
    bump_by(i);
  }
  print_ulong(count);
  putchar('\n');
  return 0;
}
