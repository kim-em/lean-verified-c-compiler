/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/bench_lib.h: what the library workloads' drivers share
 * (docs/BENCHMARKS.md, Libraries). Each driver in bench/libs/ is the main
 * of one library workload: it first checks the library against published
 * known-answer vectors (exiting 1 if one differs), then runs the library
 * over a fixed 64 KiB buffer BENCH_PASSES times (a define the workload
 * sets), each pass's input written from the previous pass's output, and
 * prints the final value. A library call that reports failure stops the
 * driver (exit 1) before its output is used. Written from the libraries' headers and the
 * published vectors, not from the libraries' code.
 */
#ifndef BENCH_LIB_H
#define BENCH_LIB_H

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef BENCH_PASSES
#error "a library workload defines BENCH_PASSES (bench/run.py)"
#endif
#if BENCH_PASSES < 1
#error "BENCH_PASSES is at least 1"
#endif

#define BENCH_BUF 65536

/* The buffer, with 16 spare bytes after it. */
static unsigned char bench_buf[BENCH_BUF + 16];

/* Fills the buffer from a 32-bit linear congruential generator (Numerical
 * Recipes constants), the top byte of each state. */
static void bench_fill(void)
{
  uint32_t s = 1;
  size_t i;
  for (i = 0; i < BENCH_BUF; i++) {
    s = s * 1664525u + 1013904223u;
    bench_buf[i] = (unsigned char)(s >> 24);
  }
}

/* Writes the N bytes the hex string HEX spells into OUT. */
static void bench_unhex(const char *hex, unsigned char *out, size_t n)
{
  size_t i;
  for (i = 0; i < n; i++) {
    int hi = hex[2 * i], lo = hex[2 * i + 1];
    hi = hi <= '9' ? hi - '0' : hi - 'a' + 10;
    lo = lo <= '9' ? lo - '0' : lo - 'a' + 10;
    out[i] = (unsigned char)(hi * 16 + lo);
  }
}

static int bench_kats, bench_failed;

/* Notes whether the N bytes at GOT are the ones HEX spells, and prints a
 * line naming WHAT if they are not. */
static void bench_check(const char *what, const unsigned char *got, const char *hex, size_t n)
{
  unsigned char want[64];
  bench_unhex(hex, want, n);
  bench_kats++;
  if (memcmp(got, want, n) != 0) {
    printf("kat %s: FAILED\n", what);
    bench_failed = 1;
  }
}

/* Notes whether a condition the vectors imply holds. */
static void bench_require(const char *what, int ok)
{
  bench_kats++;
  if (!ok) {
    printf("kat %s: FAILED\n", what);
    bench_failed = 1;
  }
}

/* Sets the N bytes at P to BYTE before a library call writes them, so
 * that a check of an output the call did not write fails (two outputs
 * compared with each other get different bytes). */
static void bench_poison(void *p, size_t n, int byte)
{
  memset(p, byte, n);
}

/* Sets each of the N bytes at P to the complement of the byte HEX spells
 * there, so that a check against HEX of an output the call did not wholly
 * write fails, whichever byte it missed. */
static void bench_poison_unlike(void *p, const char *hex, size_t n)
{
  unsigned char *q = p;
  size_t i;
  bench_unhex(hex, q, n);
  for (i = 0; i < n; i++)
    q[i] = (unsigned char)~q[i];
}

/* Stops the driver (exit 1) if a library call WHAT reported failure. */
static void bench_must(const char *what, int ok)
{
  if (!ok) {
    printf("%s: failed\n", what);
    exit(1);
  }
}

/* After the vectors: prints their verdict; nonzero if one failed (the
 * driver then exits 1 without timing anything). */
static int bench_kat_verdict(void)
{
  if (bench_failed)
    return 1;
  printf("kat: ok (%d checks)\n", bench_kats);
  return 0;
}

/* Folds the N bytes at D into the buffer at an offset that moves with
 * PASS, so that the next pass's input depends on this pass's output. */
static void bench_chain(unsigned long pass, const unsigned char *d, size_t n)
{
  size_t at = (size_t)((pass * 4099u) % (BENCH_BUF - n)), i;
  for (i = 0; i < n; i++)
    bench_buf[at + i] ^= d[i];
}

/* The 32-bit FNV-1a hash of the N bytes at P. */
static uint32_t bench_fnv(const unsigned char *p, size_t n)
{
  uint32_t h = 2166136261u;
  size_t i;
  for (i = 0; i < n; i++) {
    h ^= p[i];
    h *= 16777619u;
  }
  return h;
}

/* The last line: the pass count and the N bytes of the final value. */
static void bench_result(const unsigned char *p, size_t n)
{
  size_t i;
  printf("passes %lu result ", (unsigned long)BENCH_PASSES);
  for (i = 0; i < n; i++)
    printf("%02x", (unsigned)p[i]);
  printf(" buffer %08x\n", (unsigned)bench_fnv(bench_buf, BENCH_BUF));
}

#endif
