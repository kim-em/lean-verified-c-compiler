/* In the slice since c-2c (original work, Apache-2.0): objects with a
   volatile part of static storage duration, of the shapes the compiler
   lowers (Compile.volScopeB, Slice.volObjTy, Bounds.volShape): integer
   scalars other than _Bool, and arrays of fixed length of them, at file
   scope and as a static local (C17 6.7.3p7, 6.2.4p3). Each element is
   read; it prints 1 and exits 0 only if every initial value is the one
   defined (6.7.9p10, p17). */
#include <stdio.h>
volatile int v;
volatile unsigned char m[2][3] = { { 1, 2, 3 }, { 4, 5, 6 } };
const volatile long c = 7;

int main(void) {
  static volatile short s = 3;
  int ok = v == 0 && c == 7 && s == 3;
  int i, j;
  for (i = 0; i < 2; i++)
    for (j = 0; j < 3; j++)
      ok = ok && m[i][j] == 3 * i + j + 1;
  putchar(ok ? '1' : '0');
  putchar('\n');
  return !ok;
}
