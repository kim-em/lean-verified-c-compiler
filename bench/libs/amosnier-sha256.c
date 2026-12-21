/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/amosnier-sha256.c: the driver of the library workload
 * amosnier-sha256 (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h).
 * Known answers: the digests of the empty message and of "abc", and 1000
 * bytes of 'a' written one byte at a time (sha_256_init, sha_256_write,
 * sha_256_close) agreeing with calc_sha_256 of the same bytes. Then
 * BENCH_PASSES times: calc_sha_256 of the whole buffer, the digest folded
 * into the buffer.
 */
#include "bench_lib.h"
#include "sha-256.h"

static unsigned char as[1000];

int main(void)
{
  uint8_t h[SIZE_OF_SHA_256_HASH], one[SIZE_OF_SHA_256_HASH];
  struct Sha_256 s;
  unsigned long pass;
  size_t i;
  bench_poison(h, sizeof h, 0x5a);
  calc_sha_256(h, "", 0);
  bench_check("empty", h, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", 32);
  bench_poison(h, sizeof h, 0x5a);
  calc_sha_256(h, "abc", 3);
  bench_check("abc", h, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", 32);
  memset(as, 'a', sizeof as);
  bench_poison(one, sizeof one, 0xa5);
  sha_256_init(&s, one);
  for (i = 0; i < sizeof as; i++)
    sha_256_write(&s, as + i, 1);
  sha_256_close(&s);
  bench_poison(h, sizeof h, 0x5a);
  calc_sha_256(h, as, sizeof as);
  bench_require("bytewise", memcmp(one, h, 32) == 0);
  if (bench_kat_verdict())
    return 1;
  bench_fill();
  for (pass = 0; pass < BENCH_PASSES; pass++) {
    calc_sha_256(h, bench_buf, BENCH_BUF);
    bench_chain(pass, h, 32);
  }
  bench_result(h, 32);
  return 0;
}
