/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/packages/crypto/sha1-driver.c: the software tracker's driver
 * for Brad Conte's crypto-algorithms SHA-1 (docs/TRACKER.md, Packages). Written from the
 * library's header (sha1.h), not from its code; nothing was copied from it.
 *
 * It hashes the empty message and "abc" (the test vectors of FIPS 180-4), then 1000 bytes of 'a'
 * fed one byte at a time and the same bytes fed whole, which must agree,
 * and prints each digest in hex. It exits 1 if a result differs from the
 * published value it names, and prints with putchar only (no string
 * literal and no variadic call, so the driver itself is inside lean-cc's
 * intake).
 */
#include <stddef.h>
#include <stdio.h>
#include "sha1.h"

static const unsigned char abc[3] = {0x61, 0x62, 0x63};
static const unsigned char want_empty[20] = {0xda, 0x39, 0xa3, 0xee, 0x5e, 0x6b, 0x4b, 0x0d, 0x32, 0x55, 0xbf, 0xef, 0x95, 0x60, 0x18, 0x90, 0xaf, 0xd8, 0x07, 0x09};
static const unsigned char want_abc[20] = {0xa9, 0x99, 0x3e, 0x36, 0x47, 0x06, 0x81, 0x6a, 0xba, 0x3e, 0x25, 0x71, 0x78, 0x50, 0xc2, 0x6c, 0x9c, 0xd0, 0xd8, 0x9d};
static unsigned char as[1000];
static unsigned char one[SHA1_BLOCK_SIZE], whole[SHA1_BLOCK_SIZE];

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
  SHA1_CTX c = {0};
  unsigned char h[SHA1_BLOCK_SIZE];
  int i;
  sha1_init(&c);
  sha1_final(&c, h);
  report(h, want_empty, SHA1_BLOCK_SIZE);
  sha1_init(&c);
  sha1_update(&c, abc, 3);
  sha1_final(&c, h);
  report(h, want_abc, SHA1_BLOCK_SIZE);
  for (i = 0; i < 1000; i++)
    as[i] = 'a';
  sha1_init(&c);
  for (i = 0; i < 1000; i++)
    sha1_update(&c, as + i, 1);
  sha1_final(&c, one);
  sha1_init(&c);
  sha1_update(&c, as, 1000);
  sha1_final(&c, whole);
  report(one, whole, SHA1_BLOCK_SIZE);
  return failed;
}
