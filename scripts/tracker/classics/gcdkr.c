/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/gcdkr.c: Euclid's algorithm and a table of
 * greatest common divisors and least common multiples, written in the
 * old (K&R) style of function definition (software tracker,
 * docs/TRACKER.md).
 *
 * A former functions demo (scripts/tracker/classics/powkr.c is the
 * current one): its only construct outside lean-cc's intake was
 * the old-style function definitions with identifier lists (C17 6.9.1p6,
 * still C17, obsolescent by 6.11.7), static here, which the functions
 * unblocker's PR B admitted (external ones remain refused). It prints
 * with putchar.
 */
#include <stdio.h>

static unsigned long gcd(a, b)
  unsigned long a;
  unsigned long b;
{
  while (b != 0) {
    unsigned long t = a % b;
    a = b;
    b = t;
  }
  return a;
}

static unsigned long lcm(a, b)
  unsigned long a;
  unsigned long b;
{
  return a / gcd(a, b) * b;
}

static void print_ulong(v)
  unsigned long v;
{
  if (v >= 10)
    print_ulong(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  unsigned long i, j, l = 1, sum = 0;
  for (i = 1; i <= 12; i++) {
    for (j = 1; j <= 12; j++) {
      print_ulong(gcd(i, j));
      putchar(j == 12 ? '\n' : ' ');
    }
  }
  for (i = 1; i <= 40; i++)
    l = lcm(l, i);
  for (i = 1; i <= 3000; i++)
    for (j = 1; j <= 300; j++)
      sum += gcd(i, j);
  print_ulong(l);
  putchar('\n');
  print_ulong(sum);
  putchar('\n');
  return 0;
}
