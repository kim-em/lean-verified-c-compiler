/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/fizzbuzz.c: FizzBuzz, with fputs for the
 * words and putchar for the numbers (software tracker, docs/TRACKER.md).
 *
 * A static table of string literals' addresses (the words, C17 6.6p9),
 * which lean-cc's intake now takes; it was the strings demo until then.
 * It makes no variadic call.
 */
#include <stdio.h>

/* bench/run.py's bench-sized build sets FIZZBUZZ_LIMIT (docs/BENCHMARKS.md,
   *Classics*); without it, this is the tracker's program. */
#ifndef FIZZBUZZ_LIMIT
#define FIZZBUZZ_LIMIT 100
#endif
#define LIMIT FIZZBUZZ_LIMIT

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
