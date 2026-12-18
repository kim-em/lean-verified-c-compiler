/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/packages/crypto/sha256-driver.c: the software tracker's driver
 * for Brad Conte's crypto-algorithms SHA-256 (docs/TRACKER.md, Packages). Written from the
 * library's header (sha256.h), not from its code; nothing was copied from it.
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
#include "sha256.h"

static const unsigned char abc[3] = {0x61, 0x62, 0x63};
static const unsigned char want_empty[32] = {0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24, 0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55};
static const unsigned char want_abc[32] = {0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad};
static unsigned char as[1000];
static unsigned char one[SHA256_BLOCK_SIZE], whole[SHA256_BLOCK_SIZE];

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
  SHA256_CTX c = {0};
  unsigned char h[SHA256_BLOCK_SIZE];
  int i;
  sha256_init(&c);
  sha256_final(&c, h);
  report(h, want_empty, SHA256_BLOCK_SIZE);
  sha256_init(&c);
  sha256_update(&c, abc, 3);
  sha256_final(&c, h);
  report(h, want_abc, SHA256_BLOCK_SIZE);
  for (i = 0; i < 1000; i++)
    as[i] = 'a';
  sha256_init(&c);
  for (i = 0; i < 1000; i++)
    sha256_update(&c, as + i, 1);
  sha256_final(&c, one);
  sha256_init(&c);
  sha256_update(&c, as, 1000);
  sha256_final(&c, whole);
  report(one, whole, SHA256_BLOCK_SIZE);
  return failed;
}
