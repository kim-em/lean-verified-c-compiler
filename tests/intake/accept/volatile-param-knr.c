/* In the slice since K&R option B (original work, Apache-2.0): volatile
   parameters of K&R definitions whose types the default argument
   promotions leave unchanged (C17 6.5.2.2p6: received as the unqualified
   int, long and unsigned int), each converted on entry and stored by a
   volatile write, as a prototyped one is (6.9.1p10). The promoted
   volatile char and short parameters stay refused
   (reject/volatile-param-knr.c). It prints 6, 9 and 3 and exits 0. */
#include <stdio.h>
static int f(b) volatile int b; { return b + 1; }

static long g(x, y) volatile long x; volatile unsigned y; {
  x = x + 1;
  return x + y;
}

int h(n) volatile int n; { return n - 2; }

int main(void) {
  int r = f(5);
  long s = g(3L, 5u);
  int t = h(5);
  putchar('0' + r);
  putchar('\n');
  putchar('0' + (int)s);
  putchar('\n');
  putchar('0' + t);
  putchar('\n');
  return r != 6 || s != 9 || t != 3;
}
