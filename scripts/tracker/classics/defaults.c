/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/defaults.c: settings with fallbacks written in
 * GNU C's two-operand conditional, value ?: fallback, as GNU projects
 * write them (software tracker, docs/TRACKER.md).
 *
 * The frontend demo: its only construct outside lean-cc's intake is the
 * GNU conditional with an omitted middle operand, which lean-c-frontend
 * does not take yet (unsupported.gnu-conditional, with no unblocker of
 * its own), so it needs no other unblocker. It prints with putchar.
 */
#include <stdio.h>

static int width, height = 24, depth;

static void print_int(int v) {
  if (v >= 10)
    print_int(v / 10);
  putchar('0' + v % 10);
}

int main(void) {
  int w = width ?: 80, h = height ?: 25, d = depth ?: 8, i, total = 0;
  print_int(w);
  putchar('x');
  print_int(h);
  putchar('x');
  print_int(d);
  putchar('\n');
  for (i = 0; i < 100; i++)
    total += (i % 7) ?: 7;
  print_int(total);
  putchar('\n');
  return 0;
}
