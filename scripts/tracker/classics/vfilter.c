/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/vfilter.c: the primes below 10000 whose digits
 * sum to an odd number, chosen by a filter with the signature of a
 * v-style hook (its options a va_list), printed with putchar (software
 * tracker, docs/TRACKER.md).
 *
 * The abi-domain demo: its only construct outside lean-cc's intake is a
 * definition with a va_list parameter, outside the domain of the ABI
 * relation (decision 50). It defines no variadic function and reads no
 * va_list (no va_start or va_arg), so it does not also need the
 * varargs-defs unblocker, and it calls no variadic function, so not
 * varargs-calls either.
 *
 * The filter takes no options here: main passes 0 for the parameter, and
 * the filter only discards that pointer value, accessing no va_list
 * object. That is an x86-64 property, not a portable one: there va_list
 * is an array type, so the parameter has a pointer type (C17 6.7.6.3p7),
 * and the null pointer constant 0 converts to it (C17 6.3.2.3p3,
 * 6.5.2.2p7).
 */
#include <stdarg.h>
#include <stdio.h>

#define LIMIT 10000

static unsigned char composite[LIMIT];

static unsigned digit_sum(unsigned n) {
  unsigned s = 0;
  while (n > 0) {
    s += n % 10;
    n /= 10;
  }
  return s;
}

/* A filter in the shape of a v-style hook: its options would come in
   OPTIONS; with none, it keeps the primes whose digit sum is odd. */
static int keep(unsigned n, va_list options) {
  (void)options;
  return !composite[n] && digit_sum(n) % 2 == 1;
}

static void print_uint(unsigned long v) {
  if (v >= 10)
    print_uint(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  unsigned i, j, kept = 0;
  unsigned long sum = 0;
  composite[0] = composite[1] = 1;
  for (i = 2; i * i < LIMIT; i++)
    if (!composite[i])
      for (j = i * i; j < LIMIT; j += i)
        composite[j] = 1;
  for (i = 0; i < LIMIT; i++)
    if (keep(i, 0)) {
      kept++;
      sum += i;
      if (kept % 100 == 0) {
        print_uint(i);
        putchar('\n');
      }
    }
  print_uint(kept);
  putchar(' ');
  print_uint(sum);
  putchar('\n');
  return 0;
}
