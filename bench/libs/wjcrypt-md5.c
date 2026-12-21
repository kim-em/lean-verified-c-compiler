/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/wjcrypt-md5.c: the driver of the library workload wjcrypt-md5
 * (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h). Known answers: the digests of the empty message and of "abc", and 1000 bytes of 'a', fed one byte at a time and through Md5Calculate, each the digest of those bytes; each output prefilled unlike its answer. Then BENCH_PASSES times: Md5Initialise, one Md5Update of the whole buffer and Md5Finalise, the digest folded into the buffer.
 */
#include "bench_lib.h"
#include "WjCryptLib_Md5.h"

static unsigned char as[1000];
/* The digest of 1000 bytes of 'a' (Python's hashlib). */
static const char A1000[] = "cabe45dcc9ae5b66ba86600cca6b8ba8";

static void digest(const void *p, uint32_t n, unsigned char *h)
{
  Md5Context c;
  MD5_HASH d;
  Md5Initialise(&c);
  Md5Update(&c, p, n);
  memcpy(d.bytes, h, sizeof d.bytes); /* H's prefill (main's checks) */
  Md5Finalise(&c, &d);
  memcpy(h, d.bytes, sizeof d.bytes);
}

int main(void)
{
  unsigned char h[16];
  Md5Context c;
  MD5_HASH one, whole;
  unsigned long pass;
  size_t i;
  bench_poison_unlike(h, "d41d8cd98f00b204e9800998ecf8427e", 16);
  digest("", 0, h);
  bench_check("empty", h, "d41d8cd98f00b204e9800998ecf8427e", 16);
  bench_poison_unlike(h, "900150983cd24fb0d6963f7d28e17f72", 16);
  digest("abc", 3, h);
  bench_check("abc", h, "900150983cd24fb0d6963f7d28e17f72", 16);
  memset(as, 'a', sizeof as);
  Md5Initialise(&c);
  for (i = 0; i < sizeof as; i++)
    Md5Update(&c, as + i, 1);
  bench_poison_unlike(&one, A1000, sizeof one);
  Md5Finalise(&c, &one);
  bench_check("bytewise", one.bytes, A1000, sizeof one.bytes);
  bench_poison_unlike(&whole, A1000, sizeof whole);
  Md5Calculate(as, sizeof as, &whole);
  bench_check("1000 a", whole.bytes, A1000, sizeof whole.bytes);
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
