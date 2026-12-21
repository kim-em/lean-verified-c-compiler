/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/wjcrypt-sha256.c: the driver of the library workload wjcrypt-sha256
 * (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h). Known answers: the digests of the empty message and of "abc", and 1000 bytes of 'a', fed one byte at a time and through Sha256Calculate, each the digest of those bytes; each output prefilled unlike its answer. Then BENCH_PASSES times: Sha256Initialise, one Sha256Update of the whole buffer and Sha256Finalise, the digest folded into the buffer.
 */
#include "bench_lib.h"
#include "WjCryptLib_Sha256.h"

static unsigned char as[1000];
/* The digest of 1000 bytes of 'a' (Python's hashlib). */
static const char A1000[] = "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3";

static void digest(const void *p, uint32_t n, unsigned char *h)
{
  Sha256Context c;
  SHA256_HASH d;
  Sha256Initialise(&c);
  Sha256Update(&c, p, n);
  memcpy(d.bytes, h, sizeof d.bytes); /* H's prefill (main's checks) */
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
  bench_poison_unlike(h, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", 32);
  digest("", 0, h);
  bench_check("empty", h, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", 32);
  bench_poison_unlike(h, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", 32);
  digest("abc", 3, h);
  bench_check("abc", h, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", 32);
  memset(as, 'a', sizeof as);
  Sha256Initialise(&c);
  for (i = 0; i < sizeof as; i++)
    Sha256Update(&c, as + i, 1);
  bench_poison_unlike(&one, A1000, sizeof one);
  Sha256Finalise(&c, &one);
  bench_check("bytewise", one.bytes, A1000, sizeof one.bytes);
  bench_poison_unlike(&whole, A1000, sizeof whole);
  Sha256Calculate(as, sizeof as, &whole);
  bench_check("1000 a", whole.bytes, A1000, sizeof whole.bytes);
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
