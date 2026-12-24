/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/wordbytes.c: the bytes of integers in memory,
 * read through a pointer kept into a union of an integer and its bytes,
 * with a checksum (software tracker, docs/TRACKER.md).
 *
 * The d72-unions demo until UA2′: the address of a union member kept in
 * a pointer variable (const unsigned char *p = w.b). Taken from the
 * declared union w (C.rootedLv), it is in lean-cc's intake: an access
 * through p is opaque on the bytes the members share (C.touchKindAt,
 * docs/C-SEMANTICS.md). The same address reached through a pointer is
 * refused (slice.union-addr): wordptr.c, the demo now. It prints with
 * putchar, and assumes the little-endian layout of x86-64.
 */
#include <stdio.h>

union word {
  unsigned long n;
  unsigned char b[8];
};

static const char hex[] = "0123456789abcdef";

int main(void) {
  union word w = { 0 };
  const unsigned char *p = w.b;
  unsigned total = 0;
  int i, k;
  w.n = 0x1122334455667788UL;
  for (k = 7; k >= 0; k--) {
    putchar(hex[p[k] >> 4]);
    putchar(hex[p[k] & 15]);
  }
  putchar('\n');
  for (i = 0; i < 1000; i++) {
    w.n = (unsigned long)i * 0x2545f4914f6cdd1dUL + 7u;
    for (k = 0; k < 8; k++)
      total = total * 33u + p[k];
  }
  for (k = 28; k >= 0; k -= 4)
    putchar(hex[(total >> k) & 15u]);
  putchar('\n');
  return 0;
}
