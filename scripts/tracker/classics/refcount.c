/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/refcount.c: reference counting of shared
 * buffers with C11 atomics, as a thread-safe library does even when run
 * by one thread (software tracker, docs/TRACKER.md).
 *
 * The atomics demo: its only construct outside lean-cc's intake is atomic
 * objects and <stdatomic.h>'s operations on them (C17 7.17), so it needs
 * no other unblocker. It prints with putchar.
 */
#include <stdatomic.h>
#include <stdio.h>

#define N 8
static atomic_int refs[N];
static int freed[N];

static void retain(int i) { atomic_fetch_add(&refs[i], 1); }

static void release(int i) {
  if (atomic_fetch_sub(&refs[i], 1) == 1)
    freed[i]++;
}

int main(void) {
  int i, r;
  for (i = 0; i < N; i++)
    atomic_init(&refs[i], 1);
  for (r = 0; r < 10000; r++) {
    retain(r % N);
    retain((r * 3) % N);
    release(r % N);
    if (r % 5 == 0)
      release((r * 3) % N);
  }
  for (i = 0; i < N; i++) {
    int v = atomic_load(&refs[i]);
    putchar('0' + (v / 1000) % 10);
    putchar('0' + (v / 100) % 10);
    putchar('0' + (v / 10) % 10);
    putchar('0' + v % 10);
    putchar(i == N - 1 ? '\n' : ' ');
  }
  for (i = 0; i < N; i++)
    putchar('0' + freed[i]);
  putchar('\n');
  return 0;
}
