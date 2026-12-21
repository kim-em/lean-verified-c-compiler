/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/powkr.c: integer powers modulo a prime and
 * their digit sums, written in the old (K&R) style of function
 * definition with external linkage (software tracker, docs/TRACKER.md).
 *
 * A former functions demo (scripts/tracker/classics/fwdcall.c is the
 * current one): its only construct outside lean-cc's intake was the
 * external old-style function definitions with identifier lists (C17
 * 6.9.1p6, still C17, obsolescent by 6.11.7), which lean-cc admits at any
 * linkage since the functions unblocker's definitions PR (static ones
 * first, scripts/tracker/classics/gcdkr.c). It prints with putchar.
 */
#include <stdio.h>

unsigned long powmod(b, e, m)
  unsigned long b;
  unsigned long e;
  unsigned long m;
{
  unsigned long r = 1;
  b %= m;
  while (e != 0) {
    if (e & 1)
      r = r * b % m;
    b = b * b % m;
    e >>= 1;
  }
  return r;
}

unsigned long digitsum(v)
  unsigned long v;
{
  unsigned long s = 0;
  while (v != 0) {
    s += v % 10;
    v /= 10;
  }
  return s;
}

void print_ulong(v)
  unsigned long v;
{
  if (v >= 10)
    print_ulong(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  unsigned long b, e, total = 0;
  for (b = 2; b <= 9; b++) {
    for (e = 1; e <= 10; e++) {
      print_ulong(powmod(b, e, 1000003UL));
      putchar(e == 10 ? '\n' : ' ');
    }
  }
  for (b = 2; b <= 2000; b++)
    total += digitsum(powmod(b, b, 1000000007UL));
  print_ulong(total);
  putchar('\n');
  return 0;
}
