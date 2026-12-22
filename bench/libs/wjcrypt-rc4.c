/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/wjcrypt-rc4.c: the driver of the library workload
 * wjcrypt-rc4 (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h).
 * Known answers: the three widely published RC4 examples (keys "Key",
 * "Wiki" and "Secret"), through Rc4XorWithKey. Then BENCH_PASSES times:
 * Rc4Initialise with a 128-bit key taken from the buffer (no bytes
 * dropped), and Rc4Xor of the whole buffer, the last 16 bytes of its
 * output XORed into the key's bytes for the next pass.
 */
#include "bench_lib.h"
#include "WjCryptLib_Rc4.h"

static const char *const vec[3][3] = {
  {"Key", "Plaintext", "bbf316e8d940af0ad3"},
  {"Wiki", "pedia", "1021bf0420"},
  {"Secret", "Attack at dawn", "45a01f645fc35b383552544b9bf5"}};
static uint8_t out[BENCH_BUF];

int main(void)
{
  Rc4Context c;
  unsigned long pass;
  int k, i;
  for (k = 0; k < 3; k++) {
    uint32_t n = (uint32_t)strlen(vec[k][1]);
    bench_poison(out, n, 0xa5);
    bench_must("Rc4XorWithKey", Rc4XorWithKey((const uint8_t *)vec[k][0], (uint32_t)strlen(vec[k][0]), 0,
                                              vec[k][1], out, n) == 0);
    bench_check(vec[k][0], out, vec[k][2], n);
  }
  if (bench_kat_verdict())
    return 1;
  bench_fill();
  for (pass = 0; pass < BENCH_PASSES; pass++) {
    bench_must("Rc4Initialise", Rc4Initialise(&c, bench_buf, 16, 0) == 0);
    Rc4Xor(&c, bench_buf, out, BENCH_BUF);
    for (i = 0; i < 16; i++)
      bench_buf[i] ^= out[BENCH_BUF - 16 + i];
  }
  bench_result(out + BENCH_BUF - 16, 16);
  return 0;
}
