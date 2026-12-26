/* In the slice since #1679 (original work, Apache-2.0): volatile
   parameters of K&R definitions whose types the default argument
   promotions leave unchanged (C17 6.3.1.1p2, 6.5.2.2p6: received as the
   unqualified int, long, unsigned int, unsigned long, long long and
   unsigned long long), each converted on entry and stored by a volatile
   write, as a prototyped one is: C converts the argument on entry
   (6.9.1p10), and the store is a volatile access under the
   implementation's volatile-access profile (6.7.3p8, docs/PROFILE.md).
   They are value and conversion probes: each wide argument is above
   UINT32_MAX, so narrowing it to 32 bits changes the result, d's
   unsigned argument is above INT_MAX, so it must convert to long as
   unsigned, and u weights its arguments 1, 2 and 3, so swapping two of
   them changes its result; d's result differs from that of every
   combination of those errors.
   The promoted volatile char and short parameters stay refused
   (reject/volatile-param-knr.c). It prints 6, 9, 3, 6000000000,
   38000000000 and 1 and exits 0. */
#include <stdio.h>
static int f(b) volatile int b; { return b + 1; }

static long g(x, y) volatile long x; volatile unsigned y; {
  x = x + 1;
  return x + y;
}

int h(n) volatile int n; { return n - 2; }

static long d(a, b) volatile long a; volatile unsigned b; { return a - (long)b; }

static unsigned long long u(a, b, c) volatile unsigned long a; volatile long long b;
  volatile unsigned long long c; {
  return a + 2 * (unsigned long long)b + 3 * c;
}

static int big(x) volatile unsigned x; { return x > 2147483647u; }

static void print_u(unsigned long long v) {
  if (v >= 10) print_u(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  int r = f(5);
  long s = g(3L, 5u);
  int t = h(5);
  long e = d(9000000000L, 3000000000u);
  unsigned long long w = u(5000000000UL, 6000000000LL, 7000000000ULL);
  int z = big(3000000000u);
  print_u((unsigned long long)r); putchar('\n');
  print_u((unsigned long long)s); putchar('\n');
  print_u((unsigned long long)t); putchar('\n');
  print_u((unsigned long long)e); putchar('\n');
  print_u(w); putchar('\n');
  print_u((unsigned long long)z); putchar('\n');
  return r != 6 || s != 9 || t != 3 || e != 6000000000L || w != 38000000000ULL || z != 1;
}
