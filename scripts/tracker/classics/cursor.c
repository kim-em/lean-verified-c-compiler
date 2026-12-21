/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/cursor.c: the decimal digits of numbers
 * written through a global output cursor by a digit source, least
 * significant first, and read back reversed (software tracker,
 * docs/TRACKER.md).
 *
 * The d72-sequencing demo: its only construct outside lean-cc's intake
 * is *out++ = next_digit(), a store through the global cursor, its
 * increment and a call in one full expression. The call's body is
 * indeterminately sequenced with the increment (C17 6.5.2.2p10) and
 * precedes the store, so it could order the two if they were to one
 * object; the intake cannot tell that the store, through a pointer it
 * cannot follow, is not to out (slice.call-order). It needs no other
 * unblocker, and prints with putchar.
 */
#include <stdio.h>

static char buf[32];
static char *out;
static unsigned long pending;

static char next_digit(void) {
  char c = (char)('0' + (int)(pending % 10));
  pending /= 10;
  return c;
}

static void print_ulong(unsigned long v) {
  char *p;
  out = buf;
  pending = v;
  do
    *out++ = next_digit();
  while (pending != 0);
  for (p = out; p > buf;)
    putchar(*--p);
}

int main(void) {
  unsigned long v = 3, sum = 0;
  int i;
  for (i = 0; i < 20; i++) {
    print_ulong(v);
    putchar(i == 19 ? '\n' : ' ');
    v = v * 9 + 2;
  }
  for (i = 0; i < 50000; i++)
    sum += (unsigned long)i * 3u;
  print_ulong(sum);
  putchar('\n');
  return 0;
}
