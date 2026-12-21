/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/bcon-base64.c: the driver of the library workload
 * bcon-base64 (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h).
 * Known answers: RFC 4648's six nonempty examples (the prefixes of
 * "foobar"), each
 * encoded with base64_encode, and each published encoding decoded with
 * base64_decode. Then
 * BENCH_PASSES times: base64_encode of the whole buffer (no newlines) and
 * base64_decode of the encoding, which must have the expected length and
 * give the buffer back (else exit 1), the encoding's last 16 bytes folded into the buffer.
 */
#include "bench_lib.h"
#include "base64.h"

static const char *const enc[6] = {"Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy"};
static BYTE text[BENCH_BUF / 3 * 4 + 8], dec[BENCH_BUF + 8];

int main(void)
{
  BYTE out[16], back[16];
  unsigned long pass;
  size_t n, m;
  int k;
  for (k = 0; k < 6; k++) {
    bench_poison(out, sizeof out, 0xa5);
    n = base64_encode((const BYTE *)"foobar", out, (size_t)k + 1, 0);
    bench_must("base64_encode length", n == strlen(enc[k]));
    bench_require(enc[k], memcmp(out, enc[k], n) == 0);
    bench_poison(back, sizeof back, 0xa5);
    m = base64_decode((const BYTE *)enc[k], back, strlen(enc[k]));
    bench_require("decode", m == (size_t)k + 1 && memcmp(back, "foobar", m) == 0);
  }
  if (bench_kat_verdict())
    return 1;
  bench_fill();
  n = 0;
  for (pass = 0; pass < BENCH_PASSES; pass++) {
    n = base64_encode(bench_buf, text, BENCH_BUF, 0);
    bench_must("base64_encode length", n == (BENCH_BUF + 2) / 3 * 4);
    m = base64_decode(text, dec, n);
    if (m != BENCH_BUF || memcmp(dec, bench_buf, BENCH_BUF) != 0) {
      printf("pass %lu: decoding the encoding did not give the buffer back\n", pass);
      return 1;
    }
    bench_chain(pass, text + n - 16, 16);
  }
  bench_result(text + n - 16, 16);
  return 0;
}
