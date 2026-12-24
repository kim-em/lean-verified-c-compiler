/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE and NOTICE.
 *
 * scripts/tracker/classics/memflip.c: a record's words scrambled byte by
 * byte, through a byte view of each member written inline, then hashed
 * (software tracker, docs/TRACKER.md).
 *
 * The provenance demo: its only construct outside lean-cc's intake is a
 * store through a byte view of a structure member written inline,
 * ((unsigned char *)&r->words[i])[k] ^= ... (C17 6.5p7; slice.pun, until
 * subobject provenance, decision 52). It took over from membyte.c once
 * the slice.pun read lift admitted byte reads in place. It prints with
 * putchar.
 */
#include <stdio.h>

struct record { unsigned words[4]; unsigned tag; };

static void flip(struct record *r) {
  int i, k;
  for (i = 0; i < 4; i++)
    for (k = 0; k < 4; k++)
      ((unsigned char *)&r->words[i])[k] ^= (unsigned char)(17 * i + 5 * k + 1);
}

int main(void) {
  struct record r;
  unsigned h = 0;
  int i, k;
  for (i = 0; i < 1000; i++) {
    r.words[0] = (unsigned)i * 2654435761u;
    r.words[1] = (unsigned)i ^ 0x5a5a5a5au;
    r.words[2] = (unsigned)i << 7;
    r.words[3] = ~(unsigned)i;
    r.tag = (unsigned)i;
    flip(&r);
    for (k = 0; k < 4; k++)
      h = h * 31u + r.words[k];
    h = h * 31u + r.tag;
  }
  for (k = 28; k >= 0; k -= 4)
    putchar("0123456789abcdef"[(h >> k) & 15u]);
  putchar('\n');
  return 0;
}
