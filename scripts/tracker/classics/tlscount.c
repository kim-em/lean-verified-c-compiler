/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/tlscount.c: a parser that reports errors
 * through a thread-local error count, the way errno works (software
 * tracker, docs/TRACKER.md).
 *
 * The tls demo: its only construct outside lean-cc's intake is an object
 * with thread storage duration (_Thread_local, C17 6.2.4p4), so it needs
 * no other unblocker. It runs one thread, and prints with putchar.
 */
#include <stdio.h>

static _Thread_local int parse_errors;

/* The value of the decimal digits in s[0..n), counting a non-digit as an
   error and skipping it. The value must fit in a long. */
static long parse(const char *s, int n) {
  long v = 0;
  int i;
  for (i = 0; i < n; i++) {
    if (s[i] >= '0' && s[i] <= '9')
      v = v * 10 + (s[i] - '0');
    else
      parse_errors++;
  }
  return v;
}

static const char input[] = "12x45-678 9";

static void print_long(long v) {
  if (v >= 10)
    print_long(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  long total = 0;
  int i;
  print_long(parse(input, 11));
  putchar(' ');
  print_long(parse_errors);
  putchar('\n');
  for (i = 0; i < 1000; i++)
    total += parse(input, i % 12);
  print_long(total);
  putchar(' ');
  print_long(parse_errors);
  putchar('\n');
  return 0;
}
