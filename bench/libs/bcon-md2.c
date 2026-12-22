/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/bcon-md2.c: the driver of the library workload bcon-md2
 * (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h). Known answers: the digests of the empty message and of "abc", and 1000 bytes of 'a', fed one byte at a time and fed whole, each the digest of those bytes; each output prefilled unlike its answer. Then BENCH_PASSES times: md2_init, one md2_update of the whole buffer and md2_final, the digest folded into the buffer.
 */
#include "bench_lib.h"
#include "md2.h"

static unsigned char as[1000];
/* The digest of 1000 bytes of 'a' (Python's hashlib; RFC 1319). */
static const char A1000[] = "dd21a412ef3f285fd1f2e70a6c10a702";

static void digest(const unsigned char *p, size_t n, unsigned char *h)
{
  MD2_CTX c;
  md2_init(&c);
  md2_update(&c, p, n);
  md2_final(&c, h);
}

int main(void)
{
  unsigned char h[16], one[16];
  MD2_CTX c;
  unsigned long pass;
  size_t i;
  bench_poison_unlike(h, "8350e5a3e24c153df2275c9f80692773", 16);
  digest((const unsigned char *)"", 0, h);
  bench_check("empty", h, "8350e5a3e24c153df2275c9f80692773", 16);
  bench_poison_unlike(h, "da853b0d3f88d99b30283a69e6ded6bb", 16);
  digest((const unsigned char *)"abc", 3, h);
  bench_check("abc", h, "da853b0d3f88d99b30283a69e6ded6bb", 16);
  memset(as, 'a', sizeof as);
  md2_init(&c);
  for (i = 0; i < sizeof as; i++)
    md2_update(&c, as + i, 1);
  bench_poison_unlike(one, A1000, sizeof one);
  md2_final(&c, one);
  bench_check("bytewise", one, A1000, sizeof one);
  bench_poison_unlike(h, A1000, sizeof h);
  digest(as, sizeof as, h);
  bench_check("1000 a", h, A1000, sizeof h);
  if (bench_kat_verdict())
    return 1;
  bench_fill();
  for (pass = 0; pass < BENCH_PASSES; pass++) {
    digest(bench_buf, BENCH_BUF, h);
    bench_chain(pass, h, 16);
  }
  bench_result(h, 16);
  return 0;
}
