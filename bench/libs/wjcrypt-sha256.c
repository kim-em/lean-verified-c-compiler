/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/wjcrypt-sha256.c: the driver of the library workload wjcrypt-sha256
 * (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h). Known answers: the digests of the empty message and of "abc", and 1000 bytes of 'a' fed one byte at a time agreeing with Sha256Calculate of the same bytes. Then BENCH_PASSES times: Sha256Initialise, one Sha256Update of the whole buffer and Sha256Finalise, the digest folded into the buffer.
 */
#include "bench_lib.h"
#include "WjCryptLib_Sha256.h"

static unsigned char as[1000];

static void digest(const void *p, uint32_t n, unsigned char *h)
{
  Sha256Context c;
  SHA256_HASH d;
  Sha256Initialise(&c);
  Sha256Update(&c, p, n);
  bench_poison(&d, sizeof d, 0x5a);
  Sha256Finalise(&c, &d);
  memcpy(h, d.bytes, sizeof d.bytes);
}

int main(void)
{
  unsigned char h[32];
  Sha256Context c;
  SHA256_HASH one, whole;
  unsigned long pass;
  size_t i;
  digest("", 0, h);
  bench_check("empty", h, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", 32);
  digest("abc", 3, h);
  bench_check("abc", h, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", 32);
  memset(as, 'a', sizeof as);
  Sha256Initialise(&c);
  for (i = 0; i < sizeof as; i++)
    Sha256Update(&c, as + i, 1);
  bench_poison(&one, sizeof one, 0xa5);
  Sha256Finalise(&c, &one);
  bench_poison(&whole, sizeof whole, 0x5a);
  Sha256Calculate(as, sizeof as, &whole);
  bench_require("bytewise", memcmp(one.bytes, whole.bytes, 32) == 0);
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
