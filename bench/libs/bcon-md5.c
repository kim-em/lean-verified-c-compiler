/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/bcon-md5.c: the driver of the library workload bcon-md5
 * (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h). Known answers: the digests of the empty message and of "abc", and 1000 bytes of 'a', fed one byte at a time and fed whole, each the digest of those bytes; each output prefilled unlike its answer. Then BENCH_PASSES times: md5_init, one md5_update of the whole buffer and md5_final, the digest folded into the buffer.
 */
#include "bench_lib.h"
#include "md5.h"

static unsigned char as[1000];
/* The digest of 1000 bytes of 'a' (Python's hashlib). */
static const char A1000[] = "cabe45dcc9ae5b66ba86600cca6b8ba8";

static void digest(const unsigned char *p, size_t n, unsigned char *h)
{
  MD5_CTX c;
  md5_init(&c);
  md5_update(&c, p, n);
  md5_final(&c, h);
}

int main(void)
{
  unsigned char h[16], one[16];
  MD5_CTX c;
  unsigned long pass;
  size_t i;
  bench_poison_unlike(h, "d41d8cd98f00b204e9800998ecf8427e", 16);
  digest((const unsigned char *)"", 0, h);
  bench_check("empty", h, "d41d8cd98f00b204e9800998ecf8427e", 16);
  bench_poison_unlike(h, "900150983cd24fb0d6963f7d28e17f72", 16);
  digest((const unsigned char *)"abc", 3, h);
  bench_check("abc", h, "900150983cd24fb0d6963f7d28e17f72", 16);
  memset(as, 'a', sizeof as);
  md5_init(&c);
  for (i = 0; i < sizeof as; i++)
    md5_update(&c, as + i, 1);
  bench_poison_unlike(one, A1000, sizeof one);
  md5_final(&c, one);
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
