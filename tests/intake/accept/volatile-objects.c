/* In the slice since c-2c (original work, Apache-2.0): objects with a
   volatile part of static storage duration, of the shapes the compiler
   lowers (Compile.volScopeB, Slice.volObjTy, Bounds.volShape): integer
   scalars, _Bool among them, and arrays of fixed length of them, at file scope and as a static
   local (C17 6.7.3p7, 6.2.4p3). Each is read once; exit 0 only if
   every initial value is the one defined (6.7.9p10, p17; 256 converts
   to 1 for _Bool, 6.3.1.2p1). */
volatile int v;
volatile _Bool b = 256;
volatile unsigned char m[2][3] = { { 1, 2, 3 }, { 4, 5, 6 } };
const volatile long c = 7;

int main(void) {
  static volatile short s = 3;
  int ok = v == 0 && b == 1 && m[0][2] == 3 && m[1][0] == 4 && c == 7 && s == 3;
  return !ok;
}
