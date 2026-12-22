/* In the slice since c-2c (original work, Apache-2.0): objects with a
   volatile part of static storage duration, of the shapes the compiler
   lowers (Compile.volScopeB, Slice.volObjTy, Bounds.volShape): integer
   scalars, _Bool among them, a volatile pointer to an ordinary object,
   and arrays of fixed length of them, at file scope and as a static
   local (C17 6.7.3p7, 6.2.4p3). Defined and not accessed; exit 0. */
volatile int v;
volatile _Bool b = 1;
volatile unsigned char m[2][3] = { { 1, 2, 3 }, { 4, 5, 6 } };
int x;
int *volatile p = &x;
const volatile long c = 7;

int main(void) {
  static volatile short s = 3;
  return 0;
}
