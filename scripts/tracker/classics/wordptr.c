/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/wordptr.c: the bytes of integers in memory,
 * read through a pointer kept into a union that a structure points to,
 * with a checksum (software tracker, docs/TRACKER.md).
 *
 * The d72-unions demo: its only construct outside lean-cc's intake is
 * the address of a union member, reached through a pointer, kept in a
 * pointer variable (const unsigned char *p = bx.w->b, slice.union-addr):
 * the semantics cannot tell an access through it from one to the
 * representation of the union's other member, where C17 has distinct
 * objects. The same address taken from the declared union is in the
 * intake (wordbytes.c). It needs no other unblocker. It prints with
 * putchar, and assumes the little-endian layout of x86-64.
 */
#include <stdio.h>

union word {
  unsigned long n;
  unsigned char b[8];
};

struct box {
  union word *w;
};

static const char hex[] = "0123456789abcdef";

int main(void) {
  union word w = { 0 };
  struct box bx = { &w };
  const unsigned char *p = bx.w->b;
  unsigned total = 0;
  int i, k;
  w.n = 0x8877665544332211UL;
  for (k = 7; k >= 0; k--) {
    putchar(hex[p[k] >> 4]);
    putchar(hex[p[k] & 15]);
  }
  putchar('\n');
  for (i = 0; i < 1000; i++) {
    w.n = (unsigned long)i * 0x9e3779b97f4a7c15UL + 3u;
    for (k = 0; k < 8; k++)
      total = total * 31u + p[k];
  }
  for (k = 28; k >= 0; k -= 4)
    putchar(hex[(total >> k) & 15u]);
  putchar('\n');
  return 0;
}
