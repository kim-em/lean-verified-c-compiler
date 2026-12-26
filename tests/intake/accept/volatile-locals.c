/* In the slice since the third volatile flip (original work, Apache-2.0):
   parameters and automatic objects with a volatile part, of the shapes
   the compiler lowers (Slice.autoVolTy: integer scalars other than
   _Bool, and arrays of fixed length of them, volatile at the innermost
   elements, not const), an automatic one initialised by stores
   (Slice.compInitStep, Slice.compFunction; C17 6.7.3p7, 6.7.9p11, p13).
   Every access to one is a volatile read or write (5.1.2.3p2, p6). It
   prints 1 and exits 0 only if every value it compares (each element's
   initial value, and the values after the stores) is the one defined. */
#include <stdio.h>
static int g(volatile int p, volatile unsigned char c) {
  volatile int v = 7;
  volatile long a[3] = { p, v, c };
  int init = a[0] == p && a[1] == 7 && a[2] == c;
  v = v + p;
  a[1] = a[0] + a[2];
  return init && v == 7 + p && a[1] == p + c && a[2] == c;
}

int main(void) {
  int ok = 1, i;
  for (i = 0; i < 3; i++) {
    volatile short s = i;
    ok = ok && g(i, 200) && s == i;
  }
  putchar(ok ? '1' : '0');
  putchar('\n');
  return !ok;
}
