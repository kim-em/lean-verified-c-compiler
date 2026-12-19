/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/digits.c: the decimal digits of numbers
 * written into a global buffer by a digit source, least significant
 * first, and read back reversed (software tracker, docs/TRACKER.md).
 *
 * The d72-sequencing demo: its only construct outside lean-cc's intake
 * is buf[len++] = next_digit(), a store, an increment of a global and a
 * call in one full expression, where the call could reach the global
 * (C17 6.5.2.2p10 sequences the call indeterminately with the store's
 * operands; the slice refuses it, slice.call-order). It needs no other
 * unblocker, and prints with putchar.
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

int main(void) {
  unsigned long v = 1, sum = 0;
  int i;
  for (i = 0; i < 20; i++) {
    print_ulong(v);
    putchar(i == 19 ? '\n' : ' ');
    v = v * 7 + 1;
  }
  for (i = 0; i < 100000; i++)
    sum += (unsigned long)i * (unsigned long)i;
  print_ulong(sum);
  putchar('\n');
  return 0;
}
