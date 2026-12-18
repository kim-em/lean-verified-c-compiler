/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/packages/crypto/wjaes-driver.c: the software tracker's
 * driver for WjCryptLib's AES block cipher (docs/TRACKER.md, Packages).
 * Written from the library's header (WjCryptLib_Aes.h), not from its
 * code; nothing was copied from it.
 *
 * It encrypts the example block of FIPS 197 (2001 edition, appendix C: plaintext
 * 00112233...ff) under its 128-, 192- and 256-bit example keys
 * (000102...), prints each ciphertext in hex, decrypts it back, and exits
 * 1 if a ciphertext differs from the standard's or a decryption from the
 * plaintext. It prints with putchar only (no string literal and no
 * variadic call, so the driver itself is inside lean-cc's intake).
 */
#include <stdint.h>
#include <stdio.h>
#include "WjCryptLib_Aes.h"

/* FIPS 197 (2001), appendix C.1, C.2 and C.3: the three ciphertexts, one after
   the other. */
static const uint8_t want[48] = {
  0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30, 0xd8, 0xcd, 0xb7, 0x80, 0x70, 0xb4, 0xc5, 0x5a,
  0xdd, 0xa9, 0x7c, 0xa4, 0x86, 0x4c, 0xdf, 0xe0, 0x6e, 0xaf, 0x70, 0xa0, 0xec, 0x0d, 0x71, 0x91,
  0x8e, 0xa2, 0xb7, 0xca, 0x51, 0x67, 0x45, 0xbf, 0xea, 0xfc, 0x49, 0x90, 0x4b, 0x49, 0x60, 0x89,
};

static uint8_t key[32];
static uint8_t plain[16];

static void put_hex(const uint8_t *p, int n) {
  int i;
  for (i = 0; i < n; i++) {
    int hi = p[i] >> 4, lo = p[i] & 15;
    putchar(hi < 10 ? '0' + hi : 'a' + hi - 10);
    putchar(lo < 10 ? '0' + lo : 'a' + lo - 10);
  }
  putchar('\n');
}

int main(void) {
  AesContext ctx = {0};
  uint8_t ct[16] = {0};
  uint8_t back[16] = {0};
  int failed = 0, k, i;
  for (i = 0; i < 32; i++)
    key[i] = (uint8_t)i;
  for (i = 0; i < 16; i++)
    plain[i] = (uint8_t)(i * 0x11);
  for (k = 0; k < 3; k++) {
    if (AesInitialise(&ctx, key, (uint32_t)(16 + 8 * k)) != 0)
      return 1;
    /* Fresh bytes, none of them the plaintext, before each case. */
    for (i = 0; i < 16; i++)
      back[i] = (uint8_t)~plain[i];
    AesEncrypt(&ctx, plain, ct);
    put_hex(ct, 16);
    AesDecrypt(&ctx, ct, back);
    for (i = 0; i < 16; i++) {
      if (ct[i] != want[16 * k + i])
        failed = 1;
      if (back[i] != plain[i])
        failed = 1;
    }
  }
  return failed;
}
