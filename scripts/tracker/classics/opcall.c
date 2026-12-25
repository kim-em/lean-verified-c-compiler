/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/opcall.c: a running total folded through a
 * table of operations of an enumerated type, read through a pointer to
 * its compatible integer type (software tracker, docs/TRACKER.md).
 *
 * The enums-abi demo: its only construct outside lean-cc's intake is the
 * implicit conversion from `enum op *` to `unsigned int *` (`codes`),
 * pointers to compatible types (C17 6.7.2.2p4; GCC makes this
 * enumeration, not packed, with no negative constant and all its
 * constants in range, compatible with `unsigned int`), refused as
 * the semantics takes it as a conversion between different pointer
 * types (docs/design/ENUMS.md E3-ii, `enumPtrCompat`). It took the role
 * over from levels.c when docs/design/ENUMS.md E5 admitted named
 * enumerated parameters of variadic definitions.
 */
#include <stdio.h>

enum op { ADD, SUB, MUL };

static long apply(enum op o, long a, long b) {
  switch (o) {
  case ADD: return a + b;
  case SUB: return a - b;
  default: return a * b;
  }
}

int main(void) {
  enum op ops[9] = { MUL, ADD, SUB, MUL, ADD, SUB, MUL, ADD, SUB };
  unsigned int *codes = ops;
  long s = 1;
  int i;
  for (i = 0; i < 9; i++)
    s = apply((enum op)codes[i], s, i + 1);
  printf("%ld\n", s);
  return 0;
}
