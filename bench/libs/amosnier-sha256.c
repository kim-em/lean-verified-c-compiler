/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/amosnier-sha256.c: the driver of the library workload
 * amosnier-sha256 (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h).
 * Known answers: the digests of the empty message and of "abc", and 1000
 * bytes of 'a' written one byte at a time (sha_256_init, sha_256_write,
 * sha_256_close) and through calc_sha_256, each the digest of those bytes
 * (each output prefilled unlike its answer). Then
 * BENCH_PASSES times: calc_sha_256 of the whole buffer, the digest folded
 * into the buffer.
 */
#include "bench_lib.h"
#include "sha-256.h"

static unsigned char as[1000];
/* The digest of 1000 bytes of 'a' (Python's hashlib). */
static const char A1000[] = "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3";

int main(void)
{
  uint8_t h[SIZE_OF_SHA_256_HASH], one[SIZE_OF_SHA_256_HASH];
  struct Sha_256 s;
  unsigned long pass;
  size_t i;
  bench_poison_unlike(h, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", 32);
  calc_sha_256(h, "", 0);
  bench_check("empty", h, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", 32);
  bench_poison_unlike(h, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", 32);
  calc_sha_256(h, "abc", 3);
  bench_check("abc", h, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", 32);
  memset(as, 'a', sizeof as);
  bench_poison_unlike(one, A1000, sizeof one);
  sha_256_init(&s, one);
  for (i = 0; i < sizeof as; i++)
    sha_256_write(&s, as + i, 1);
  sha_256_close(&s);
  bench_check("bytewise", one, A1000, sizeof one);
  bench_poison_unlike(h, A1000, sizeof h);
  calc_sha_256(h, as, sizeof as);
  bench_check("1000 a", h, A1000, sizeof h);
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
