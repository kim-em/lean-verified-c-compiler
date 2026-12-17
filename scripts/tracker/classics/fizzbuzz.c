/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/fizzbuzz.c: FizzBuzz, with fputs for the
 * words and putchar for the numbers (software tracker, docs/TRACKER.md).
 *
 * The strings demo: its only construct outside lean-cc's intake is the
 * string literal as an expression (the arguments of fputs). It calls no
 * variadic function, so it does not also need the varargs-calls
 * unblocker, and initialises no array from a string literal, so not
 * string-init either.
 */
#include <stdio.h>

#define LIMIT 100

static void print_uint(unsigned v) {
  if (v >= 10)
    print_uint(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  unsigned i;
  for (i = 1; i <= LIMIT; i++) {
    if (i % 15 == 0)
      fputs("FizzBuzz", stdout);
    else if (i % 3 == 0)
      fputs("Fizz", stdout);
    else if (i % 5 == 0)
      fputs("Buzz", stdout);
    else
      print_uint(i);
    putchar('\n');
  }
  return 0;
}
