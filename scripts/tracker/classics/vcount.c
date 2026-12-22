/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/vcount.c: an interrupt-style event counter
 * simulated in memory, its count volatile, bumped with ++ and += as a
 * handler would (software tracker, docs/TRACKER.md).
 *
 * The volatile demo: its only construct outside lean-cc's intake is a
 * volatile read-modify-write (C17 6.5.2.4p2, 6.5.16.2p3), a completeness limit of
 * c-2c's first flip, which admitted volatile objects of static storage
 * duration with their reads and stores (ticks.c, the demo before). No
 * string literal is used and no variadic function is called.
 *
 * It prints the count and a checksum of its values, in hexadecimal.
 */
#include <stdio.h>

static volatile unsigned long count;

static void handler(unsigned long n) {
  count++;
  count += n & 3ul;
}

static void hex8(unsigned long v) {
  char hex[] = {'0', '1', '2', '3', '4', '5', '6', '7',
                '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'};
  int i;
  for (i = 28; i >= 0; i -= 4)
    putchar(hex[(v >> i) & 15ul]);
  putchar('\n');
}

int main(void) {
  /* unsigned long has at least 32 bits (C17 5.2.4.2.1); the checksum is
     reduced modulo 2^32 explicitly. */
  unsigned long sum = 0, x = 7;
  int i;
  for (i = 0; i < 64; i++) {
    x = (x * 75ul + 74ul) % 65537ul;
    handler(x);
    sum = (sum * 33ul + count) & 0xfffffffful;
  }
  hex8(count);
  hex8(sum);
  return 0;
}
