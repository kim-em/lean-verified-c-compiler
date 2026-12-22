/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/heapsort.c: heap sort of (key, serial) records
 * by key, then a check that equal keys keep no particular order, with a
 * fingerprint (the serial sum) of the records that survive (software tracker, docs/TRACKER.md).
 *
 * It copies records by structure assignment (C17 6.5.16.1), which
 * lean-cc's intake now takes for a structure with no padding byte; it was
 * the aggregates demo until then. It prints with putchar.
 */
#include <stdio.h>

struct rec {
  unsigned key;
  unsigned serial;
};

/* bench/run.py's bench-sized build sets HEAPSORT_N (docs/BENCHMARKS.md,
   *Classics*); without it, this is the tracker's program. */
#ifndef HEAPSORT_N
#define HEAPSORT_N 5000
#endif
#define N HEAPSORT_N
static struct rec heap[N];

static void sift(int i, int n) {
  for (;;) {
    int c = 2 * i + 1;
    struct rec t = { 0, 0 };
    if (c >= n)
      return;
    if (c + 1 < n && heap[c + 1].key > heap[c].key)
      c++;
    if (heap[i].key >= heap[c].key)
      return;
    t = heap[i];
    heap[i] = heap[c];
    heap[c] = t;
    i = c;
  }
}

static void print_uint(unsigned long v) {
  if (v >= 10)
    print_uint(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  unsigned long seed = 2463534242UL, serials = 0, sum = 0;
  int i, n;
  for (i = 0; i < N; i++) {
    seed = (seed * 1103515245UL + 12345UL) & 0x7fffffffUL;
    heap[i].key = (unsigned)(seed >> 16) % 1000u;
    heap[i].serial = (unsigned)i;
  }
  for (i = N / 2 - 1; i >= 0; i--)
    sift(i, N);
  for (n = N - 1; n > 0; n--) {
    struct rec t = { 0, 0 };
    t = heap[0];
    heap[0] = heap[n];
    heap[n] = t;
    sift(0, n);
  }
  for (i = 0; i < N; i++) {
    if (i > 0 && heap[i - 1].key > heap[i].key)
      return 1;
    serials += heap[i].serial;
    sum = (sum * 31u + heap[i].key) & 0xffffffffUL;
  }
  for (i = 0; i < 10; i++) {
    print_uint(heap[i * (N / 10)].key);
    putchar(i == 9 ? '\n' : ' ');
  }
  print_uint(serials);
  putchar(' ');
  print_uint(sum);
  putchar('\n');
  return 0;
}
