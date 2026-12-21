/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/endian.c: the bytes of integers in memory, read
 * through a union of an integer and its bytes, with a checksum (software
 * tracker, docs/TRACKER.md).
 *
 * It was the d72-unions demo (the address of a union member, the byte
 * array that decays when it is passed to sum_bytes, slice.union-addr)
 * until d72-unions U2 exempted a member address passed to a parameter
 * the callee only dereferences; lean-cc now compiles it. It prints with
 * putchar. It assumes the little-endian layout of x86-64.
 */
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
  for (i = 0; i < 1000; i++) {
    w.n = (unsigned long)i * 0x9e3779b97f4a7c15UL;
    total += sum_bytes(w.b, 8);
  }
  for (k = 28; k >= 0; k -= 4)
    putchar(hex[(total >> k) & 15u]);
  putchar('\n');
  return 0;
}
