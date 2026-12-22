/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/digits.c: the decimal digits of numbers
 * written into a global buffer by a digit source, least significant
 * first, and read back reversed (software tracker, docs/TRACKER.md).
 *
 * It was the d72-sequencing demo (buf[len++] = next_digit(), a store, an
 * increment of a global and a call in one full expression, slice.call-order)
 * until d72-sequencing S1 let the intake see that an element of the named
 * array buf and the variable len are different objects; lean-cc now
 * compiles it. It prints with putchar.
 */
#include <stdio.h>

static char buf[32];
static int len;
static unsigned long pending;

static char next_digit(void) {
  char c = (char)('0' + (int)(pending % 10));
  pending /= 10;
  return c;
}

static void print_ulong(unsigned long v) {
  len = 0;
  pending = v;
  do
    buf[len++] = next_digit();
  while (pending != 0);
  while (len > 0)
    putchar(buf[--len]);
}

/* bench/run.py's bench-sized build sets DIGITS_COUNT (docs/BENCHMARKS.md,
   *Classics*); without it, this is the tracker's program. */
#ifndef DIGITS_COUNT
#define DIGITS_COUNT 100000
#endif

int main(void) {
  unsigned long v = 1, sum = 0;
  int i;
  for (i = 0; i < 20; i++) {
    print_ulong(v);
    putchar(i == 19 ? '\n' : ' ');
    v = v * 7 + 1;
  }
  for (i = 0; i < DIGITS_COUNT; i++)
    sum += (unsigned long)i * (unsigned long)i;
  print_ulong(sum);
  putchar('\n');
  return 0;
}
