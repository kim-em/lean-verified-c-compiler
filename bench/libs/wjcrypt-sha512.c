/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/wjcrypt-sha512.c: the driver of the library workload wjcrypt-sha512
 * (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h). Known answers: the digests of the empty message and of "abc", and 1000 bytes of 'a' fed one byte at a time agreeing with Sha512Calculate of the same bytes. Then BENCH_PASSES times: Sha512Initialise, one Sha512Update of the whole buffer and Sha512Finalise, the digest folded into the buffer.
 */
#include "bench_lib.h"
#include "WjCryptLib_Sha512.h"

static unsigned char as[1000];

static void digest(const void *p, uint32_t n, unsigned char *h)
{
  Sha512Context c;
  SHA512_HASH d;
  Sha512Initialise(&c);
  Sha512Update(&c, p, n);
  bench_poison(&d, sizeof d, 0x5a);
  Sha512Finalise(&c, &d);
  memcpy(h, d.bytes, sizeof d.bytes);
}

int main(void)
{
  unsigned char h[64];
  Sha512Context c;
  SHA512_HASH one, whole;
  unsigned long pass;
  size_t i;
  digest("", 0, h);
  bench_check("empty", h, "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e", 64);
  digest("abc", 3, h);
  bench_check("abc", h, "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f", 64);
  memset(as, 'a', sizeof as);
  Sha512Initialise(&c);
  for (i = 0; i < sizeof as; i++)
    Sha512Update(&c, as + i, 1);
  bench_poison(&one, sizeof one, 0xa5);
  Sha512Finalise(&c, &one);
  bench_poison(&whole, sizeof whole, 0x5a);
  Sha512Calculate(as, sizeof as, &whole);
  bench_require("bytewise", memcmp(one.bytes, whole.bytes, 64) == 0);
  if (bench_kat_verdict())
    return 1;
  bench_fill();
  for (pass = 0; pass < BENCH_PASSES; pass++) {
    digest(bench_buf, BENCH_BUF, h);
    bench_chain(pass, h, 64);
  }
  bench_result(h, 64);
  return 0;
}
