/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/bcon-arcfour.c: the driver of the library workload
 * bcon-arcfour (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h).
 * Known answers: the three widely published RC4 examples (keys "Key",
 * "Wiki" and "Secret"), each key stream XORed with its plaintext. Then
 * BENCH_PASSES times: arcfour_key_setup with a 128-bit key taken from the
 * buffer, and arcfour_generate_stream of a key stream the buffer's length,
 * its last 16 bytes XORed into the key's bytes for the next pass.
 */
#include "bench_lib.h"
#include "arcfour.h"

static const char *const vec[3][3] = {
  {"Key", "Plaintext", "bbf316e8d940af0ad3"},
  {"Wiki", "pedia", "1021bf0420"},
  {"Secret", "Attack at dawn", "45a01f645fc35b383552544b9bf5"}};
static BYTE stream[BENCH_BUF];

int main(void)
{
  BYTE state[256], out[16];
  unsigned long pass;
  size_t n, i;
  int k;
  for (k = 0; k < 3; k++) {
    n = strlen(vec[k][1]);
    arcfour_key_setup(state, (const BYTE *)vec[k][0], (int)strlen(vec[k][0]));
    bench_poison(out, sizeof out, 0xa5);
    arcfour_generate_stream(state, out, n);
    for (i = 0; i < n; i++)
      out[i] ^= (BYTE)vec[k][1][i];
    bench_check(vec[k][0], out, vec[k][2], n);
  }
  if (bench_kat_verdict())
    return 1;
  bench_fill();
  for (pass = 0; pass < BENCH_PASSES; pass++) {
    arcfour_key_setup(state, bench_buf, 16);
    arcfour_generate_stream(state, stream, BENCH_BUF);
    for (i = 0; i < 16; i++)
      bench_buf[i] ^= stream[BENCH_BUF - 16 + i];
  }
  bench_result(stream + BENCH_BUF - 16, 16);
  return 0;
}
