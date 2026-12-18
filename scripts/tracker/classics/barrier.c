/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/barrier.c: a benchmark loop kept from being
 * folded away by an empty inline-assembly barrier on its accumulator, as
 * benchmark harnesses' DoNotOptimize does (software tracker,
 * docs/TRACKER.md).
 *
 * The asm demo: its only construct outside lean-cc's intake is GNU inline
 * assembly (an empty template with a "+r" operand), so it needs no other
 * unblocker. It prints with putchar.
 */
#include <stdio.h>

static void keep(unsigned long *v) {
  __asm__ __volatile__("" : "+r"(*v));
}

static void print_ulong(unsigned long v) {
  if (v >= 10)
    print_ulong(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  unsigned long acc = 0, i;
  for (i = 0; i < 1000000; i++) {
    acc += i ^ (i >> 3);
    keep(&acc);
  }
  print_ulong(acc);
  putchar('\n');
  return 0;
}
