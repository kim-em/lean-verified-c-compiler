/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/bcon-rot13.c: the driver of the library workload bcon-rot13
 * (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h). Known answers:
 * rot13 of "Hello, World!" is "Uryyb, Jbeyq!", and rot13 of that gives
 * the string back; rot13 of both alphabets rotates each letter by 13 and
 * leaves digits, space and punctuation alone. Then BENCH_PASSES times: rot13 of a string the
 * buffer's length (the buffer's bytes mapped to printable ASCII), after
 * which the character at a position that moves with the pass is replaced
 * by the next printable character (which does not commute with rot13).
 */
#include "bench_lib.h"
#include "rot-13.h"

static char text[BENCH_BUF + 1];

int main(void)
{
  char s[] = "Hello, World!";
  char abc[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789 !~";
  unsigned long pass;
  size_t i;
  rot13(s);
  bench_require("rot13", strcmp(s, "Uryyb, Jbeyq!") == 0);
  rot13(s);
  bench_require("inverse", strcmp(s, "Hello, World!") == 0);
  rot13(abc);
  bench_require("alphabet", strcmp(abc, "NOPQRSTUVWXYZABCDEFGHIJKLMnopqrstuvwxyzabcdefghijklm0123456789 !~") == 0);
  if (bench_kat_verdict())
    return 1;
  bench_fill();
  for (i = 0; i < BENCH_BUF; i++)
    text[i] = (char)(' ' + bench_buf[i] % 95);
  text[BENCH_BUF] = 0;
  for (pass = 0; pass < BENCH_PASSES; pass++) {
    rot13(text);
    i = (size_t)((pass * 4099u) % BENCH_BUF);
    text[i] = (char)(' ' + (text[i] - ' ' + 1) % 95);
  }
  memcpy(bench_buf, text, BENCH_BUF);
  bench_result((const unsigned char *)text, 16);
  return 0;
}
