/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/bcon-aes.c: the driver of the library workload bcon-aes
 * (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h). Known answers:
 * FIPS-197 appendix C's three examples (AES-128, -192 and -256), each
 * encrypted with aes_encrypt and decrypted back with aes_decrypt. Then
 * BENCH_PASSES times: aes_key_setup of a 128-bit key taken from the
 * buffer, and aes_encrypt_cbc of the whole buffer, its last block folded
 * into the buffer.
 */
#include "bench_lib.h"
#include "aes.h"

static const char *const keys[3] = {
  "000102030405060708090a0b0c0d0e0f",
  "000102030405060708090a0b0c0d0e0f1011121314151617",
  "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"};
static const char *const cts[3] = {
  "69c4e0d86a7b0430d8cdb78070b4c55a", "dda97ca4864cdfe06eaf70a0ec0d7191",
  "8ea2b7ca516745bfeafc49904b496089"};
static unsigned char ct[BENCH_BUF];

int main(void)
{
  WORD ks[60];
  BYTE key[32], pt[16], out[16], back[16], iv[16];
  unsigned long pass;
  int k;
  bench_unhex("00112233445566778899aabbccddeeff", pt, 16);
  for (k = 0; k < 3; k++) {
    bench_unhex(keys[k], key, 16 + 8 * k);
    aes_key_setup(key, ks, 128 + 64 * k);
    bench_poison(out, sizeof out, 0xa5);
    aes_encrypt(pt, out, ks, 128 + 64 * k);
    bench_check("encrypt", out, cts[k], 16);
    bench_poison(back, sizeof back, 0xa5);
    aes_decrypt(out, back, ks, 128 + 64 * k);
    bench_require("decrypt", memcmp(back, pt, 16) == 0);
  }
  if (bench_kat_verdict())
    return 1;
  bench_fill();
  memset(iv, 0, sizeof iv);
  for (pass = 0; pass < BENCH_PASSES; pass++) {
    aes_key_setup(bench_buf, ks, 128);
    bench_must("aes_encrypt_cbc", aes_encrypt_cbc(bench_buf, BENCH_BUF, ct, ks, 128, iv) != 0);
    memcpy(iv, ct + BENCH_BUF - 16, 16);
    bench_chain(pass, iv, 16);
  }
  bench_result(iv, 16);
  return 0;
}
