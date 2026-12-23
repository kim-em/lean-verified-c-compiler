/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/constcommon.c: a countdown from a limit that
 * a tentative definition leaves zero, built with -fcommon (software
 * tracker, docs/TRACKER.md).
 *
 * The common demo: its only construct outside lean-cc's intake is a
 * common definition of a const-qualified object, `const int bottom;`
 * under -fcommon (a tentative definition, C17 6.9.2, which -fcommon
 * makes a common symbol; its value is zero, 6.9.2p2). It prints with
 * putchar.
 */
#include <stdio.h>

const int bottom;

int main(void) {
  for (int n = 3; n > bottom; n--)
    putchar('0' + n);
  putchar('\n');
  return 0;
}
