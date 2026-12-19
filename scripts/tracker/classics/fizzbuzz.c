/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/fizzbuzz.c: FizzBuzz, with fputs for the
 * words and putchar for the numbers (software tracker, docs/TRACKER.md).
 *
 * The strings demo: its only construct outside lean-cc's intake is a
 * string literal's address in a static initialiser (the table of
 * words; literals as expressions in function bodies are in the slice).
 * It calls no variadic function, so it does not also need the
 * varargs-calls unblocker.
 */
#include <stdio.h>

#define LIMIT 100

static const char *const words[] = { "FizzBuzz", "Fizz", "Buzz" };

static void print_uint(unsigned v) {
  if (v >= 10)
    print_uint(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  unsigned i;
  for (i = 1; i <= LIMIT; i++) {
    if (i % 15 == 0)
      fputs(words[0], stdout);
    else if (i % 3 == 0)
      fputs(words[1], stdout);
    else if (i % 5 == 0)
      fputs(words[2], stdout);
    else
      print_uint(i);
    putchar('\n');
  }
  return 0;
}
