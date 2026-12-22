/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/endian.c: the bytes of integers in memory, read through
 * a union of an integer and its own bytes, with checksums (the software tracker,
 * docs/TRACKER.md); it was the d72-unions demo until d72-unions U2 exempted it.
 * It prints with putchar and assumes the little-endian layout of x86-64. ECNT,
 * the checksum loop's count, is set by bench/run.py's bench-sized build (#1266);
 * this comment keeps every later line and byte offset (TrackerTheorems/Endian).
 */
#ifndef ECNT
#define ECNT 1000
#endif
#include <stdio.h>

union word {
  unsigned long n;
  unsigned char b[8];
};

static unsigned sum_bytes(const unsigned char *p, int k) {
  unsigned s = 0;
  while (k-- > 0)
    s = s * 31u + p[k];
  return s;
}

static const char hex[] = "0123456789abcdef";

int main(void) {
  union word w = { 0 };
  unsigned total = 0;
  int i, k;
  w.n = 0x0102030405060708UL;
  for (k = 0; k < 8; k++) {
    putchar(hex[w.b[k] >> 4]);
    putchar(hex[w.b[k] & 15]);
  }
  putchar('\n');
  for (i = 0; i < ECNT; i++) {
    w.n = (unsigned long)i * 0x9e3779b97f4a7c15UL;
    total += sum_bytes(w.b, 8);
  }
  for (k = 28; k >= 0; k -= 4)
    putchar(hex[(total >> k) & 15u]);
  putchar('\n');
  return 0;
}
