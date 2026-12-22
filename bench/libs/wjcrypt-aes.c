/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/wjcrypt-aes.c: the driver of the library workload
 * wjcrypt-aes (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h).
 * Known answers: FIPS-197 appendix C's three examples (AES-128, -192 and
 * -256), each encrypted with AesEncrypt and decrypted back with
 * AesDecrypt. Then BENCH_PASSES times: AesInitialise with a 128-bit key
 * taken from the buffer, and the whole buffer encrypted in CBC mode (the
 * chaining XOR is the driver's, one AesEncryptInPlace per block), the last
 * block folded into the buffer.
 */
#include "bench_lib.h"
#include "WjCryptLib_Aes.h"

static const char *const keys[3] = {
  "000102030405060708090a0b0c0d0e0f",
  "000102030405060708090a0b0c0d0e0f1011121314151617",
  "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"};
static const char *const cts[3] = {
  "69c4e0d86a7b0430d8cdb78070b4c55a", "dda97ca4864cdfe06eaf70a0ec0d7191",
  "8ea2b7ca516745bfeafc49904b496089"};

int main(void)
{
  AesContext c;
  uint8_t key[32], pt[16], out[16], back[16], iv[16];
  unsigned long pass;
  size_t off;
  int k, i;
  bench_unhex("00112233445566778899aabbccddeeff", pt, 16);
  for (k = 0; k < 3; k++) {
    bench_unhex(keys[k], key, 16 + 8 * k);
    bench_must("AesInitialise", AesInitialise(&c, key, 16 + 8 * k) == 0);
    bench_poison(out, sizeof out, 0xa5);
    AesEncrypt(&c, pt, out);
    bench_check("encrypt", out, cts[k], 16);
    bench_poison(back, sizeof back, 0xa5);
    AesDecrypt(&c, out, back);
    bench_require("decrypt", memcmp(back, pt, 16) == 0);
  }
  if (bench_kat_verdict())
    return 1;
  bench_fill();
  memset(iv, 0, sizeof iv);
  for (pass = 0; pass < BENCH_PASSES; pass++) {
    bench_must("AesInitialise", AesInitialise(&c, bench_buf, AES_KEY_SIZE_128) == 0);
    for (off = 0; off < BENCH_BUF; off += 16) {
      for (i = 0; i < 16; i++)
        iv[i] ^= bench_buf[off + i];
      AesEncryptInPlace(&c, iv);
    }
    bench_chain(pass, iv, 16);
  }
  bench_result(iv, 16);
  return 0;
}
