/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/packages/crypto/md5-driver.c: the software tracker's driver
 * for Brad Conte's crypto-algorithms MD5 (docs/TRACKER.md, Packages). Written from the
 * library's header (md5.h), not from its code; nothing was copied from it.
 *
 * It hashes the empty message and "abc" (the test vectors of RFC 1321), then 1000 bytes of 'a'
 * fed one byte at a time and the same bytes fed whole, which must agree,
 * and prints each digest in hex. It exits 1 if a result differs from the
 * published value it names, and prints with putchar only (no string
 * literal and no variadic call, so the driver itself is inside lean-cc's
 * intake).
 */
#include <stddef.h>
#include <stdio.h>
#include "md5.h"

static const unsigned char abc[3] = {0x61, 0x62, 0x63};
static const unsigned char want_empty[16] = {0xd4, 0x1d, 0x8c, 0xd9, 0x8f, 0x00, 0xb2, 0x04, 0xe9, 0x80, 0x09, 0x98, 0xec, 0xf8, 0x42, 0x7e};
static const unsigned char want_abc[16] = {0x90, 0x01, 0x50, 0x98, 0x3c, 0xd2, 0x4f, 0xb0, 0xd6, 0x96, 0x3f, 0x7d, 0x28, 0xe1, 0x7f, 0x72};
static unsigned char as[1000];
static unsigned char one[MD5_BLOCK_SIZE], whole[MD5_BLOCK_SIZE];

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
  MD5_CTX c = {0};
  unsigned char h[MD5_BLOCK_SIZE];
  int i;
  md5_init(&c);
  md5_final(&c, h);
  report(h, want_empty, MD5_BLOCK_SIZE);
  md5_init(&c);
  md5_update(&c, abc, 3);
  md5_final(&c, h);
  report(h, want_abc, MD5_BLOCK_SIZE);
  for (i = 0; i < 1000; i++)
    as[i] = 'a';
  md5_init(&c);
  for (i = 0; i < 1000; i++)
    md5_update(&c, as + i, 1);
  md5_final(&c, one);
  md5_init(&c);
  md5_update(&c, as, 1000);
  md5_final(&c, whole);
  report(one, whole, MD5_BLOCK_SIZE);
  return failed;
}
