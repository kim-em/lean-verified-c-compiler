/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/levels.c: a tally of readings at a severity
 * level, a variadic function whose named parameter is of an enumerated
 * type (software tracker, docs/TRACKER.md).
 *
 * The enums-abi demo: its only construct outside lean-cc's intake is a named
 * parameter of enumerated type of a variadic definition (`level`), refused
 * until ENUMS.md E5 gives enumerated types a variadic class. The
 * trailing arguments are ints, read by va_arg. It took the role over
 * from lights.c when docs/design/ENUMS.md E3-ii admitted enumerated
 * parameters, results and calls.
 */
#include <stdarg.h>
#include <stdio.h>

enum level { LOW, MID, HIGH };

static long tally(enum level level, int n, ...) {
  va_list ap;
  long s = 0;
  int i;
  va_start(ap, n);
  for (i = 0; i < n; i++)
    s += (long)va_arg(ap, int) * (level + 1);
  va_end(ap);
  return s;
}

int main(void) {
  printf("%ld\n", tally(LOW, 3, 1, 2, 3));
  printf("%ld\n", tally(MID, 4, 5, 6, 7, 8));
  printf("%ld\n", tally(HIGH, 0));
  return 0;
}
