/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/zlib-adler32.c: the driver of the library workload
 * zlib-adler32 (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h).
 * Known answers: adler32 of "Wikipedia" is 0x11e60398, the initial value
 * is 1, adler32_combine of the checksums of the buffer's two halves is
 * the checksum of the whole, and so is adler32 continued over the buffer
 * in pieces of 1, 15, 16, 5551, 5552 and 5553 bytes (about NMAX, zlib's
 * block). Then BENCH_PASSES times: adler32 of the
 * whole buffer, continuing the running checksum, which is folded into the
 * buffer.
 */
#include "bench_lib.h"
#include "zlib.h"

int main(void)
{
  static const size_t piece[6] = {1, 15, 16, 5551, 5552, 5553};
  uLong a, h1, h2;
  size_t off, k;
  unsigned long pass;
  unsigned char d[4];
  bench_require("Wikipedia", adler32(1L, (const Bytef *)"Wikipedia", 9) == 0x11e60398UL);
  bench_require("initial", adler32(0L, Z_NULL, 0) == 1UL);
  bench_fill();
  h1 = adler32(1L, bench_buf, BENCH_BUF / 2);
  h2 = adler32(1L, bench_buf + BENCH_BUF / 2, BENCH_BUF / 2);
  bench_require("combine", adler32_combine(h1, h2, BENCH_BUF / 2) == adler32(1L, bench_buf, BENCH_BUF));
  a = 1L;
  for (off = 0, k = 0; off < BENCH_BUF; off += piece[k % 6], k++)
    a = adler32(a, bench_buf + off, (uInt)(off + piece[k % 6] <= BENCH_BUF ? piece[k % 6] : BENCH_BUF - off));
  bench_require("pieces", a == adler32(1L, bench_buf, BENCH_BUF));
  if (bench_kat_verdict())
    return 1;
  a = 1L;
  for (pass = 0; pass < BENCH_PASSES; pass++) {
    a = adler32(a, bench_buf, BENCH_BUF);
    d[0] = (unsigned char)(a >> 24);
    d[1] = (unsigned char)(a >> 16);
    d[2] = (unsigned char)(a >> 8);
    d[3] = (unsigned char)a;
    bench_chain(pass, d, 4);
  }
  bench_result(d, 4);
  return 0;
}
