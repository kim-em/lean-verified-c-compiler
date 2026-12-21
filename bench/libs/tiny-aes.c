/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/tiny-aes.c: the driver of the library workload tiny-aes
 * (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h), with the
 * library's default configuration (AES-128; ECB, CBC and CTR). Known
 * answers: FIPS-197 appendix C.1 (AES_ECB_encrypt, and AES_ECB_decrypt
 * back), and NIST SP 800-38A's AES-128 CBC (F.2.1) and CTR (F.5.1)
 * examples' first block. Then BENCH_PASSES times, with a key taken from
 * the buffer: the whole buffer encrypted in place with
 * AES_CBC_encrypt_buffer, then with AES_CTR_xcrypt_buffer, the last block
 * folded into the buffer.
 */
#include "bench_lib.h"
#include "aes.h"

static uint8_t work[BENCH_BUF];

int main(void)
{
  struct AES_ctx c;
  uint8_t key[16], iv[16], blk[16], pt[16];
  unsigned long pass;
  bench_unhex("000102030405060708090a0b0c0d0e0f", key, 16);
  bench_unhex("00112233445566778899aabbccddeeff", pt, 16);
  memcpy(blk, pt, 16);
  AES_init_ctx(&c, key);
  AES_ECB_encrypt(&c, blk);
  bench_check("ecb", blk, "69c4e0d86a7b0430d8cdb78070b4c55a", 16);
  AES_ECB_decrypt(&c, blk);
  bench_require("ecb decrypt", memcmp(blk, pt, 16) == 0);
  bench_unhex("2b7e151628aed2a6abf7158809cf4f3c", key, 16);
  bench_unhex("000102030405060708090a0b0c0d0e0f", iv, 16);
  bench_unhex("6bc1bee22e409f96e93d7e117393172a", blk, 16);
  AES_init_ctx_iv(&c, key, iv);
  AES_CBC_encrypt_buffer(&c, blk, 16);
  bench_check("cbc", blk, "7649abac8119b246cee98e9b12e9197d", 16);
  bench_unhex("f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff", iv, 16);
  bench_unhex("6bc1bee22e409f96e93d7e117393172a", blk, 16);
  AES_init_ctx_iv(&c, key, iv);
  AES_CTR_xcrypt_buffer(&c, blk, 16);
  bench_check("ctr", blk, "874d6191b620e3261bef6864990db6ce", 16);
  if (bench_kat_verdict())
    return 1;
  bench_fill();
  memset(iv, 0, sizeof iv);
  for (pass = 0; pass < BENCH_PASSES; pass++) {
    memcpy(work, bench_buf, BENCH_BUF);
    AES_init_ctx_iv(&c, bench_buf, iv);
    AES_CBC_encrypt_buffer(&c, work, BENCH_BUF);
    AES_ctx_set_iv(&c, iv);
    AES_CTR_xcrypt_buffer(&c, work, BENCH_BUF);
    memcpy(iv, work + BENCH_BUF - 16, 16);
    bench_chain(pass, iv, 16);
  }
  bench_result(iv, 16);
  return 0;
}
