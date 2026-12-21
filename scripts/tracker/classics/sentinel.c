/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/sentinel.c: a table of operations with a
 * sentinel entry, an integer converted to a function pointer as
 * SQLite's SQLITE_TRANSIENT is (software tracker, docs/TRACKER.md).
 *
 * The fn-ptr demo: since fn-ptr F3b-ii, its only construct outside
 * lean-cc's intake is the conversion of an integer to a pointer to a
 * function (fn-ptr F5).
 */
#include <stdio.h>

struct acc { int v; };
typedef void (*op)(struct acc *);

static void inc(struct acc *a) { a->v += 1; }
static void dbl(struct acc *a) { a->v *= 2; }

static void run(struct acc *a, op *ops, int n) {
  op skip = (op)-1;
  int i;
  for (i = 0; i < n; i++)
    if (ops[i] != skip)
      ops[i](a);
}

int main(void) {
  op ops[4];
  struct acc a = { 1 };
  ops[0] = inc; ops[1] = (op)-1; ops[2] = dbl; ops[3] = inc;
  run(&a, ops, 4);
  printf("%d\n", a.v);
  return 0;
}
