/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/bcon-sha256.c: the driver of the library workload bcon-sha256
 * (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h). Known answers: the digests of the empty message and of "abc", and 1000 bytes of 'a' fed one byte at a time agreeing with the same bytes fed whole. Then BENCH_PASSES times: sha256_init, one sha256_update of the whole buffer and sha256_final, the digest folded into the buffer.
 */
#include "bench_lib.h"
#include "sha256.h"

static unsigned char as[1000];

static void digest(const unsigned char *p, size_t n, unsigned char *h)
{
  SHA256_CTX c;
  sha256_init(&c);
  sha256_update(&c, p, n);
  bench_poison(h, 32, 0x5a);
  sha256_final(&c, h);
}

int main(void)
{
  unsigned char h[32], one[32];
  SHA256_CTX c;
  unsigned long pass;
  size_t i;
  digest((const unsigned char *)"", 0, h);
  bench_check("empty", h, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", 32);
  digest((const unsigned char *)"abc", 3, h);
  bench_check("abc", h, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", 32);
  memset(as, 'a', sizeof as);
  sha256_init(&c);
  for (i = 0; i < sizeof as; i++)
    sha256_update(&c, as + i, 1);
  bench_poison(one, sizeof one, 0xa5);
  sha256_final(&c, one);
  digest(as, sizeof as, h);
  bench_require("bytewise", memcmp(one, h, 32) == 0);
  if (bench_kat_verdict())
    return 1;
  bench_fill();
  for (pass = 0; pass < BENCH_PASSES; pass++) {
    digest(bench_buf, BENCH_BUF, h);
    bench_chain(pass, h, 32);
  }
  bench_result(h, 32);
  return 0;
}
