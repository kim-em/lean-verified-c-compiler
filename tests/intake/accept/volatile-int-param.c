/* In the slice since the third volatile flip (original work, Apache-2.0):
   a volatile int parameter (C17 6.7.3p7, 6.9.1p10: it is received at its
   declared type), the control of reject/volatile-bool-param.c, whose
   _Bool parameter stays refused. It prints 6 and exits 0. */
#include <stdio.h>
int f(volatile int b) { return b + 1; }

int main(void) {
  int r = f(5);
  putchar('0' + r);
  putchar('\n');
  return r != 6;
}
