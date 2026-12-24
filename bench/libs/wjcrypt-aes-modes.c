/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/wjcrypt-aes-modes.c: the driver of the library workload
 * wjcrypt-aes-modes (docs/BENCHMARKS.md, Libraries;
 * bench/libs/bench_lib.h). Known answers: NIST SP 800-38A's AES-128 CBC
 * (F.2.1) and OFB (F.4.1) examples' first block, each decrypted back
 * (AesCbcDecrypt; OFB is its own inverse), and AES-CTR's output over 64
 * bytes, in one call and in four 16-byte calls, each the known ciphertext
 * (each output prefilled unlike it), and inverting itself.
 * Then BENCH_PASSES times, with a 128-bit key taken from the buffer: the
 * whole buffer encrypted with AesCbcEncrypt, that ciphertext with AesOfbXor,
 * and that with AesCtrXor, the last block folded into the buffer.
 */
#include "bench_lib.h"
#include "WjCryptLib_AesCbc.h"
#include "WjCryptLib_AesCtr.h"
#include "WjCryptLib_AesOfb.h"

static uint8_t a[BENCH_BUF], b[BENCH_BUF];
/* Bytes 0 to 63 under AES-128 CTR with the key above and the counter
 * block of WjCryptLib's layout: the IV's first 8 bytes, then a big-endian
 * 64-bit block index from 0 (openssl enc -aes-128-ctr with IV
 * 00010203040506070000000000000000). */
static const char CTR64[] = "720e9ce07f16a1cfb1879f565abdfd1cb4200130171bd632e12e964baf8338c3"
                            "fb28945b6c4c3c4533849bf042e52e8ffe944e1e32193c0629a4970f346a9a44";

int main(void)
{
  AesContext aes;
  AesCbcContext cbc;
  AesOfbContext ofb;
  AesCtrContext ctr;
  uint8_t key[16], iv[16], pt[64], out[64], back[64], piece[64];
  unsigned long pass;
  int i;
  bench_unhex("2b7e151628aed2a6abf7158809cf4f3c", key, 16);
  bench_unhex("000102030405060708090a0b0c0d0e0f", iv, 16);
  bench_unhex("6bc1bee22e409f96e93d7e117393172a", pt, 16);
  bench_must("AesInitialise", AesInitialise(&aes, key, AES_KEY_SIZE_128) == 0);
  AesCbcInitialise(&cbc, &aes, iv);
  bench_poison(out, sizeof out, 0xa5);
  bench_must("AesCbcEncrypt", AesCbcEncrypt(&cbc, pt, out, 16) == 0);
  bench_check("cbc", out, "7649abac8119b246cee98e9b12e9197d", 16);
  AesCbcInitialise(&cbc, &aes, iv);
  bench_poison(back, sizeof back, 0xa5);
  bench_must("AesCbcDecrypt", AesCbcDecrypt(&cbc, out, back, 16) == 0);
  bench_require("cbc decrypt", memcmp(back, pt, 16) == 0);
  AesOfbInitialise(&ofb, &aes, iv);
  bench_poison(out, sizeof out, 0xa5);
  AesOfbXor(&ofb, pt, out, 16);
  bench_check("ofb", out, "3b3fd92eb72dad20333449f8e83cfb4a", 16);
  AesOfbInitialise(&ofb, &aes, iv);
  bench_poison(back, sizeof back, 0xa5);
  AesOfbXor(&ofb, out, back, 16);
  bench_require("ofb inverse", memcmp(back, pt, 16) == 0);
  for (i = 0; i < 64; i++)
    pt[i] = (uint8_t)i;
  AesCtrInitialise(&ctr, &aes, iv);
  bench_poison_unlike(out, CTR64, sizeof out);
  AesCtrXor(&ctr, pt, out, 64);
  bench_check("ctr", out, CTR64, sizeof out);
  AesCtrInitialise(&ctr, &aes, iv);
  bench_poison_unlike(piece, CTR64, sizeof piece);
  for (i = 0; i < 64; i += 16)
    AesCtrXor(&ctr, pt + i, piece + i, 16);
  bench_check("ctr pieces", piece, CTR64, sizeof piece);
  AesCtrInitialise(&ctr, &aes, iv);
  bench_poison(back, sizeof back, 0xa5);
  AesCtrXor(&ctr, out, back, 64);
  bench_require("ctr inverse", memcmp(back, pt, 64) == 0);
  if (bench_kat_verdict())
    return 1;
  bench_fill();
  memset(iv, 0, sizeof iv);
  for (pass = 0; pass < BENCH_PASSES; pass++) {
    bench_must("AesInitialise", AesInitialise(&aes, bench_buf, AES_KEY_SIZE_128) == 0);
    AesCbcInitialise(&cbc, &aes, iv);
    bench_must("AesCbcEncrypt", AesCbcEncrypt(&cbc, bench_buf, a, BENCH_BUF) == 0);
    AesOfbInitialise(&ofb, &aes, iv);
    AesOfbXor(&ofb, a, b, BENCH_BUF);
    AesCtrInitialise(&ctr, &aes, iv);
    AesCtrXor(&ctr, b, a, BENCH_BUF);
    memcpy(iv, a + BENCH_BUF - 16, 16);
    bench_chain(pass, iv, 16);
  }
  bench_result(iv, 16);
  return 0;
}
