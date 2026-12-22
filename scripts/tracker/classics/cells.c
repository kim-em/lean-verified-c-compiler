/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/cells.c: Lisp-style cells, each a tag and a
 * union of a number and a pointer to another cell, summed along a chain
 * (software tracker, docs/TRACKER.md).
 *
 * It was the d72-ptr-bytes demo (member accesses to a union that holds a
 * pointer, slice.ptr-bytes) until #440 PR 3 lifted that refusal; lean-cc
 * now compiles it. It prints with putchar.
 */
#include <stdio.h>

struct cell;
union value {
  long num;
  struct cell *next;
};
struct cell {
  int is_link;
  union value v;
};

/* bench/run.py's bench-sized build sets CELLS_N (docs/BENCHMARKS.md,
   *Classics*); without it, this is the tracker's program. */
#ifndef CELLS_N
#define CELLS_N 64
#endif
#define N CELLS_N
static struct cell pool[N];

static long sum_chain(struct cell *c) {
  long s = 0;
  while (c->is_link) {
    s += 1;
    c = c->v.next;
  }
  return s * 1000 + c->v.num;
}

static void print_long(long v) {
  if (v >= 10)
    print_long(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  int i;
  for (i = 0; i < N - 1; i++) {
    pool[i].is_link = 1;
    pool[i].v.next = &pool[i + 1];
  }
  pool[N - 1].is_link = 0;
  pool[N - 1].v.num = 42;
  for (i = 0; i < N; i += 9) {
    print_long(sum_chain(&pool[i]));
    putchar('\n');
  }
  return 0;
}
