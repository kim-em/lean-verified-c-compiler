/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE and NOTICE.
 *
 * scripts/tracker/classics/membyte.c: a checksum over the bytes of a
 * record's words, read through a byte view of each member written
 * inline (software tracker, docs/TRACKER.md).
 *
 * The provenance demo until the slice.pun read lift: its only construct
 * outside lean-cc's intake was a byte view of a structure member written
 * inline, ((const unsigned char *)&r->words[i])[k] (C17 6.5p7; slice.pun),
 * a read in place, which the intake takes since; memflip.c took over. It
 * took over from bytetype.c once #599's C2 admitted byte members reached
 * through a cast. It prints with putchar.
 */
#include <stdio.h>

struct record { unsigned words[4]; unsigned tag; };

static unsigned byte_sum(const struct record *r) {
  unsigned s = 0;
  int i, k;
  for (i = 0; i < 4; i++)
    for (k = 0; k < 4; k++)
      s = s * 33u + ((const unsigned char *)&r->words[i])[k];
  return s;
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
    h = h * 31u + byte_sum(&r);
  }
  for (k = 28; k >= 0; k -= 4)
    putchar("0123456789abcdef"[(h >> k) & 15u]);
  putchar('\n');
  return 0;
}
