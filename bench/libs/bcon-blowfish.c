/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/bcon-blowfish.c: the driver of the library workload
 * bcon-blowfish (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h).
 * Known answers: three of Eric Young's published Blowfish vectors (64-bit
 * keys), each encrypted with blowfish_encrypt and decrypted back with
 * blowfish_decrypt. Then BENCH_PASSES times: blowfish_key_setup of a
 * 128-bit key taken from the buffer, and the whole buffer encrypted in
 * CBC mode (the chaining XOR is the driver's, one blowfish_encrypt per
 * 8-byte block), the last block folded into the buffer.
 */
#include "bench_lib.h"
#include "blowfish.h"

static const char *const vec[3][3] = {
  {"0000000000000000", "0000000000000000", "4ef997456198dd78"},
  {"ffffffffffffffff", "ffffffffffffffff", "51866fd5b85ecb8a"},
  {"3000000000000000", "1000000000000001", "7d856f9a613063f2"}};
static BLOWFISH_KEY ks;

int main(void)
{
  BYTE key[8], pt[8], out[8], back[8], iv[8], blk[8];
  unsigned long pass;
  size_t off;
  int k, i;
  for (k = 0; k < 3; k++) {
    bench_unhex(vec[k][0], key, 8);
    bench_unhex(vec[k][1], pt, 8);
    blowfish_key_setup(key, &ks, 8);
    bench_poison(out, sizeof out, 0xa5);
    blowfish_encrypt(pt, out, &ks);
    bench_check("encrypt", out, vec[k][2], 8);
    bench_poison(back, sizeof back, 0xa5);
    blowfish_decrypt(out, back, &ks);
    bench_require("decrypt", memcmp(back, pt, 8) == 0);
  }
  if (bench_kat_verdict())
    return 1;
  bench_fill();
  memset(iv, 0, sizeof iv);
  for (pass = 0; pass < BENCH_PASSES; pass++) {
    blowfish_key_setup(bench_buf, &ks, 16);
    for (off = 0; off < BENCH_BUF; off += 8) {
      for (i = 0; i < 8; i++)
        blk[i] = bench_buf[off + i] ^ iv[i];
      blowfish_encrypt(blk, iv, &ks);
    }
    bench_chain(pass, iv, 8);
  }
  bench_result(iv, 8);
  return 0;
}
