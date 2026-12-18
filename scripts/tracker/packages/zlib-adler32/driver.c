/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/packages/zlib-adler32/driver.c: the software tracker's
 * driver for zlib's Adler-32 checksum (adler32.c; docs/TRACKER.md,
 * Packages). Written from zlib's interface (zlib.h: adler32 and
 * adler32_combine), not from its code; nothing was copied from it.
 *
 * It checksums "Wikipedia" (whose Adler-32, 0x11e60398, is the usual
 * worked example) and 100000 bytes of a fixed pattern, whole, in pieces
 * of 1 to 5552 bytes (5552 is the largest run zlib sums before a modular
 * reduction), and as two halves combined with adler32_combine; prints
 * the checksums in hex; and exits 1 if the example's differs from its
 * published value or the ways of computing one checksum disagree. It
 * prints with putchar only (no string literal and no variadic call, so
 * the driver itself is inside lean-cc's intake).
 */
#include <stdio.h>
#include "zlib.h"

#define N 100000

static const Bytef wiki[9] = {'W', 'i', 'k', 'i', 'p', 'e', 'd', 'i', 'a'};
static Bytef data[N];

static void put_hex(uLong v) {
  int i;
  for (i = 28; i >= 0; i -= 4) {
    int d = (int)((v >> i) & 15);
    putchar(d < 10 ? '0' + d : 'a' + d - 10);
  }
  putchar('\n');
}

int main(void) {
  uLong a, whole, piece, combined, first, second;
  unsigned long seed = 1;
  int failed = 0, step, i;
  a = adler32(adler32(0L, Z_NULL, 0), wiki, 9);
  put_hex(a);
  if (a != 0x11e60398UL)
    failed = 1;
  for (i = 0; i < N; i++) {
    seed = (seed * 1103515245UL + 12345UL) & 0x7fffffffUL;
    data[i] = (Bytef)(seed >> 16);
  }
  whole = adler32(adler32(0L, Z_NULL, 0), data, N);
  put_hex(whole);
  for (step = 1; step <= 5552; step = step * 3 + 1) {
    piece = adler32(0L, Z_NULL, 0);
    for (i = 0; i < N; i += step)
      piece = adler32(piece, data + i, (uInt)(N - i < step ? N - i : step));
    if (piece != whole)
      failed = 1;
  }
  first = adler32(adler32(0L, Z_NULL, 0), data, N / 2);
  second = adler32(adler32(0L, Z_NULL, 0), data + N / 2, N - N / 2);
  combined = adler32_combine(first, second, (z_off_t)(N - N / 2));
  put_hex(combined);
  if (combined != whole)
    failed = 1;
  return failed;
}
