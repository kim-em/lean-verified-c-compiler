/* In the slice since K&R option B (original work, Apache-2.0): volatile
   parameters of K&R definitions whose types the default argument
   promotions leave unchanged (C17 6.3.1.1p2, 6.5.2.2p6: received as the
   unqualified int, long, unsigned int, unsigned long, long long and
   unsigned long long), each converted on entry and stored by a volatile
   write, as a prototyped one is (6.9.1p10). The values need a long's
   high word and exceed INT_MAX as unsigned, so a narrowed or
   sign-extended pass fails. The promoted volatile char and short
   parameters stay refused (reject/volatile-param-knr.c). It prints 6,
   9, 3, 2000000000, 4000000000 and 1 and exits 0. */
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
  return a + (unsigned long long)b + c;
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
  long e = d(5000000000L, 3000000000u);
  unsigned long long w = u(1000000000UL, 1000000000LL, 2000000000ULL);
  int z = big(3000000000u);
  print_u((unsigned long long)r); putchar('\n');
  print_u((unsigned long long)s); putchar('\n');
  print_u((unsigned long long)t); putchar('\n');
  print_u((unsigned long long)e); putchar('\n');
  print_u(w); putchar('\n');
  print_u((unsigned long long)z); putchar('\n');
  return r != 6 || s != 9 || t != 3 || e != 2000000000L || w != 4000000000ULL || z != 1;
}
