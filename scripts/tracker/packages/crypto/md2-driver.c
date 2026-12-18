/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/packages/crypto/md2-driver.c: the software tracker's driver
 * for Brad Conte's crypto-algorithms MD2 (docs/TRACKER.md, Packages). Written from the
 * library's header (md2.h), not from its code; nothing was copied from it.
 *
 * It hashes the empty message and "abc" (the test vectors of RFC 1319), then 1000 bytes of 'a'
 * fed one byte at a time and the same bytes fed whole, which must agree,
 * and prints each digest in hex. It exits 1 if a result differs from the
 * published value it names, and prints with putchar only (no string
 * literal and no variadic call, so the driver itself is inside lean-cc's
 * intake).
 */
#include <stddef.h>
#include <stdio.h>
#include "md2.h"

static const unsigned char abc[3] = {0x61, 0x62, 0x63};
static const unsigned char want_empty[16] = {0x83, 0x50, 0xe5, 0xa3, 0xe2, 0x4c, 0x15, 0x3d, 0xf2, 0x27, 0x5c, 0x9f, 0x80, 0x69, 0x27, 0x73};
static const unsigned char want_abc[16] = {0xda, 0x85, 0x3b, 0x0d, 0x3f, 0x88, 0xd9, 0x9b, 0x30, 0x28, 0x3a, 0x69, 0xe6, 0xde, 0xd6, 0xbb};
static unsigned char as[1000];
static unsigned char one[MD2_BLOCK_SIZE], whole[MD2_BLOCK_SIZE];

static void put_hex(const unsigned char *p, int n) {
  int i;
  for (i = 0; i < n; i++) {
    int hi = p[i] >> 4, lo = p[i] & 15;
    putchar(hi < 10 ? '0' + hi : 'a' + hi - 10);
    putchar(lo < 10 ? '0' + lo : 'a' + lo - 10);
  }
  putchar('\n');
}

static int failed;

/* Prints the N bytes at GOT and notes whether they equal WANT. */
static void report(const unsigned char *got, const unsigned char *want, int n) {
  int i;
  put_hex(got, n);
  for (i = 0; i < n; i++)
    if (got[i] != want[i])
      failed = 1;
}

int main(void) {
  MD2_CTX c = {0};
  unsigned char h[MD2_BLOCK_SIZE];
  int i;
  md2_init(&c);
  md2_final(&c, h);
  report(h, want_empty, MD2_BLOCK_SIZE);
  md2_init(&c);
  md2_update(&c, abc, 3);
  md2_final(&c, h);
  report(h, want_abc, MD2_BLOCK_SIZE);
  for (i = 0; i < 1000; i++)
    as[i] = 'a';
  md2_init(&c);
  for (i = 0; i < 1000; i++)
    md2_update(&c, as + i, 1);
  md2_final(&c, one);
  md2_init(&c);
  md2_update(&c, as, 1000);
  md2_final(&c, whole);
  report(one, whole, MD2_BLOCK_SIZE);
  return failed;
}
