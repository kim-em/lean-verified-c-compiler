/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/bcon-sha1.c: the driver of the library workload bcon-sha1
 * (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h). Known answers: the digests of the empty message and of "abc", and 1000 bytes of 'a', fed one byte at a time and fed whole, each the digest of those bytes; each output prefilled unlike its answer. Then BENCH_PASSES times: sha1_init, one sha1_update of the whole buffer and sha1_final, the digest folded into the buffer.
 */
#include "bench_lib.h"
#include "sha1.h"

static unsigned char as[1000];
/* The digest of 1000 bytes of 'a' (Python's hashlib). */
static const char A1000[] = "291e9a6c66994949b57ba5e650361e98fc36b1ba";

static void digest(const unsigned char *p, size_t n, unsigned char *h)
{
  SHA1_CTX c;
  sha1_init(&c);
  sha1_update(&c, p, n);
  sha1_final(&c, h);
}

int main(void)
{
  unsigned char h[20], one[20];
  SHA1_CTX c;
  unsigned long pass;
  size_t i;
  bench_poison_unlike(h, "da39a3ee5e6b4b0d3255bfef95601890afd80709", 20);
  digest((const unsigned char *)"", 0, h);
  bench_check("empty", h, "da39a3ee5e6b4b0d3255bfef95601890afd80709", 20);
  bench_poison_unlike(h, "a9993e364706816aba3e25717850c26c9cd0d89d", 20);
  digest((const unsigned char *)"abc", 3, h);
  bench_check("abc", h, "a9993e364706816aba3e25717850c26c9cd0d89d", 20);
  memset(as, 'a', sizeof as);
  sha1_init(&c);
  for (i = 0; i < sizeof as; i++)
    sha1_update(&c, as + i, 1);
  bench_poison_unlike(one, A1000, sizeof one);
  sha1_final(&c, one);
  bench_check("bytewise", one, A1000, sizeof one);
  bench_poison_unlike(h, A1000, sizeof h);
  digest(as, sizeof as, h);
  bench_check("1000 a", h, A1000, sizeof h);
  if (bench_kat_verdict())
    return 1;
  bench_fill();
  for (pass = 0; pass < BENCH_PASSES; pass++) {
    digest(bench_buf, BENCH_BUF, h);
    bench_chain(pass, h, 20);
  }
  bench_result(h, 20);
  return 0;
}
