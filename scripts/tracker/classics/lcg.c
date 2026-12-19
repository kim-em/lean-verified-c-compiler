/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/lcg.c: the C standard's example random number
 * generator (C17 7.22.2.2p5), its state kept in a block-scope static
 * (software tracker, docs/TRACKER.md).
 *
 * It was the names demo: its one construct that was outside lean-cc's
 * intake is an object with static storage declared in a block (C17
 * 6.2.4p3), whose symbol the slice takes since block-scope statics
 * (Names.blockStatic), so it compiles. It prints with putchar.
 */
#include <stdio.h>

static int rand_seeded(int reseed, unsigned seed) {
  static unsigned long next = 1;
  if (reseed)
    next = seed;
  next = next * 1103515245UL + 12345UL;
  return (int)((next / 65536UL) % 32768UL);
}

static void print_uint(unsigned long v) {
  if (v >= 10)
    print_uint(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  unsigned long sum = 0;
  int i;
  for (i = 0; i < 10; i++) {
    print_uint((unsigned long)rand_seeded(0, 0));
    putchar(i == 9 ? '\n' : ' ');
  }
  print_uint((unsigned long)rand_seeded(1, 7u));
  putchar('\n');
  for (i = 0; i < 100000; i++)
    sum += (unsigned long)rand_seeded(0, 0);
  print_uint(sum);
  putchar('\n');
  return 0;
}
