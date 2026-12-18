/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/packages/crypto/arcfour-driver.c: the software
 * tracker's driver for Brad Conte's crypto-algorithms ARCFOUR (RC4)
 * (docs/TRACKER.md, Packages). Written from the library's header
 * (arcfour.h), not from its code; nothing was copied from it.
 *
 * It encrypts the two widely published RC4 examples (key "Key",
 * plaintext "Plaintext"; key "Wiki", plaintext "pedia") by XOR with the
 * generated keystream, prints each ciphertext in hex, and exits 1 if one
 * differs from its published value. It prints with putchar only (no
 * string literal and no variadic call, so the driver itself is inside
 * lean-cc's intake).
 */
#include <stddef.h>
#include <stdio.h>
#include "arcfour.h"

static const unsigned char key1[3] = {'K', 'e', 'y'};
static const unsigned char pt1[9] = {'P', 'l', 'a', 'i', 'n', 't', 'e', 'x', 't'};
static const unsigned char ct1[9] = {0xbb, 0xf3, 0x16, 0xe8, 0xd9, 0x40, 0xaf, 0x0a, 0xd3};
static const unsigned char key2[4] = {'W', 'i', 'k', 'i'};
static const unsigned char pt2[5] = {'p', 'e', 'd', 'i', 'a'};
static const unsigned char ct2[5] = {0x10, 0x21, 0xbf, 0x04, 0x20};

static int failed;

static void put_hex(const unsigned char *p, int n) {
  int i;
  for (i = 0; i < n; i++) {
    int hi = p[i] >> 4, lo = p[i] & 15;
    putchar(hi < 10 ? '0' + hi : 'a' + hi - 10);
    putchar(lo < 10 ? '0' + lo : 'a' + lo - 10);
  }
  putchar('\n');
}

static void check(const unsigned char *key, int klen, const unsigned char *pt, const unsigned char *want, int n) {
  unsigned char state[256] = {0};
  unsigned char ks[16] = {0};
  unsigned char ct[16] = {0};
  int i;
  arcfour_key_setup(state, key, klen);
  arcfour_generate_stream(state, ks, (size_t)n);
  for (i = 0; i < n; i++) {
    ct[i] = (unsigned char)(pt[i] ^ ks[i]);
    if (ct[i] != want[i])
      failed = 1;
  }
  put_hex(ct, n);
}

int main(void) {
  check(key1, 3, pt1, ct1, 9);
  check(key2, 4, pt2, ct2, 5);
  return failed;
}
