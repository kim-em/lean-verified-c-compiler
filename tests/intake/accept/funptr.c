/* In the slice since fn-ptr F3a (original work, Apache-2.0): pointers
   to functions of prototyped, non-variadic types whose parameters and
   result are integer types or pointers, at any depth, to an integer,
   floating type or void (a void result too). A function designator decays
   to a pointer to the function (C17 6.3.2.1p4), which a static
   initialiser may name (6.6p9), and a call through the pointer calls it
   (6.5.2.2p1, the type it is called at being the function's own,
   6.5.2.2p9). A null pointer to a function compares unequal to every
   pointer that designates a function (6.3.2.3p3), two null pointers
   compare equal (6.3.2.3p4), and so do pointers to the same function
   (6.5.9p6), and a conditional with a null pointer constant as one
   operand gives either (6.5.15p6). A call through a pointer passes all six register
   arguments, one passes nine, three on the stack (#776; each
   distinct, so a lost or swapped one shows), and one the most an
   indirect call may pass, 22, calls a
   void function, passes and returns an object pointer, and a pointer
   copied whole by __builtin_memcpy calls the same function. */
#include <stddef.h>
int putchar(int c);

static long add(long a, long b) { return a + b; }
static long sub(long a, long b) { return a - b; }
long mul(long a, long b) { return a * b; }
static long mod(long a, long b) { return a % b; }

/* A dispatch table, as rpn's. */
static long (*const ops[4])(long, long) = {add, sub, mul, mod};
int (*fp)(int);
static int (*hook)(int) = 0;

static long six(long a, long b, long c, long d, long e, long f) {
  return a + 10 * b + 100 * c + 1000 * d + 10000 * e + 100000 * f;
}
static long (*sixp)(long, long, long, long, long, long) = six;

static long nine(long a, long b, long c, long d, long e, long f, long g, long h, long i) {
  return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h + 9 * i - 10 * (g - h) * i;
}
static long (*ninep)(long, long, long, long, long, long, long, long, long) = nine;

/* The most INTEGER arguments an indirect call may pass (22: Typed's
   maxCallArgs), 16 on the stack, each position weighted apart, so a
   lost, swapped or corrupted argument, the last stack slot's included,
   shows (with argument k equal to k: the sum of k * k, 3795). */
static long many(long a1, long a2, long a3, long a4, long a5, long a6, long a7, long a8, long a9, long a10, long a11, long a12, long a13, long a14, long a15, long a16, long a17, long a18, long a19, long a20, long a21, long a22) {
  return a1 + 2 * a2 + 3 * a3 + 4 * a4 + 5 * a5 + 6 * a6 + 7 * a7 + 8 * a8 + 9 * a9 + 10 * a10
         + 11 * a11 + 12 * a12 + 13 * a13 + 14 * a14 + 15 * a15 + 16 * a16 + 17 * a17 + 18 * a18
         + 19 * a19 + 20 * a20 + 21 * a21 + 22 * a22;
}
static long (*manyp)(long, long, long, long, long, long, long, long, long, long, long, long, long, long, long, long, long, long, long, long, long, long) = many;

static int twice(int x) { return 2 * x; }
static int neg(int x) { return -x; }

static int counter;
static void bump(int by) { counter += by; }
static int *second(int *a) { return a + 1; }
/* A pointer to double is a pointer value in a signature (#869). */
static double *dnext(double *a) { return a + 1; }
/* And a pointer to const float, a qualified floating pointee. */
static const float *fnext(const float *a) { return a + 1; }

int main(void) {
  if (ops[0](3, 4) != 7 || ops[1](3, 4) != -1 || ops[2](3, 4) != 12 || ops[3](7, 4) != 3) return 1;
  putchar('o');
  if (fp || hook != 0 || fp != hook) return 2;
  fp = twice;
  if (!fp || fp(5) != 10 || (*fp)(6) != 12) return 3;
  _Bool bt = fp;
  int (*z)(int) = (void *)0;
  if (z || bt != 1) return 9;
  z = fp;
  z = (void *)0;
  _Bool bf = z;
  if (bf || z != 0) return 10;
  putchar('c');
  int (*g)(int) = neg;
  if (g == fp || g(3) != -3) return 4;
  g = fp;
  if (g != fp || g != twice || g == neg) return 5;
  putchar('e');
  int (*h)(int) = fp == twice ? neg : twice;
  if (h(2) != -2) return 6;
  h = fp == neg ? neg : twice;
  if (h(2) != 4) return 6;
  /* A null pointer constant as the other operand (6.5.15p3, p6): the
     result has the function pointer's type, the callable one or null. */
  int (*n1)(int) = fp == twice ? fp : (void *)0;
  int (*n2)(int) = fp == neg ? fp : (void *)0;
  int (*n3)(int) = fp == neg ? (void *)0 : fp;
  if (!n1 || n1(4) != 8 || n2 || n2 != 0 || n3(1) != 2) return 16;
  int (*n4)(int) = fp == twice ? (void *)0 : fp;
  if (n4 || n4 != 0) return 18;
  /* (void *)0 compared with a function pointer, either way round, and
     cast to one: a null pointer constant (6.3.2.3p3, 6.5.9p2, 6.5.4), as
     the frontend converts it since the pin of #887. */
  int (*n5)(int) = (int (*)(int))(void *)0;
  if (fp == (void *)0 || (void *)0 == fp || n5 != (void *)0 || !((void *)0 == n5)) return 19;
  if (!((void *)0 != fp) || (void *)0 != n5) return 21;
  /* The same through <stddef.h>'s NULL (7.19p3), either way round. */
  int (*n6)(int) = NULL;
  if (fp == NULL || NULL == fp || n6 != NULL || !(NULL == n6)) return 20;
  /* Independently of the (void *)0 spelling: a truth test, and against
     a pointer initialised from the integer constant 0, both ways round. */
  int (*z0)(int) = 0;
  if (n5 || n6 || !(n5 == z0) || !(z0 == n5) || n6 != z0 || z0 != n6) return 22;
  void (*vf)(int) = bump;
  vf(3);
  vf(4);
  if (counter != 7) return 11;
  int arr[2] = {5, 9};
  int *(*pf)(int *) = second;
  if (*pf(arr) != 9) return 12;
  double darr[2];
  double *(*dp)(double *) = dnext;
  if (dp(darr) != darr + 1) return 17;
  float farr[2];
  const float *(*cfp)(const float *) = fnext;
  if (cfp(farr) != farr + 1) return 26;
  int (*cp)(int) = 0;
  __builtin_memcpy(&cp, &fp, sizeof cp);
  if (cp != fp || cp(21) != 42) return 13;
  long (*local[2])(long, long) = {mul, 0};
  if (local[1] || local[0](6, 7) != 42 || local[0] != ops[2]) return 7;
  if (sixp(1, 2, 3, 4, 5, 6) != 654321) return 8;
  if (ninep(1, 10, 100, 1000, 10000, 100000, 7, 30, 500) != 774110) return 14;
  if (manyp(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22) != 3795) return 15;
  /* The same calls with nonzero upper halves (H = 2^32), in register and
     stack positions, slot 22's included, so a 32-bit store or a
     zero-extension of an argument shows. */
  long H = 4294967296L;
  if (sixp(H + 1, 2 * H + 2, 3 * H + 3, 4 * H + 4, 5 * H + 5, 6 * H + 6) != 2810287296740337L) return 23;
  if (ninep(H + 1, 10, H + 100, 1000, H + 10000, 100000, H + 7, H + 30, H + 500) != 1129577172958L) return 24;
  if (manyp(1 * H + 1, 2 * H + 2, 3 * H + 3, 4 * H + 4, 5 * H + 5, 6 * H + 6, 7 * H + 7, 8 * H + 8, 9 * H + 9, 10 * H + 10, 11 * H + 11, 12 * H + 12, 13 * H + 13, 14 * H + 14, 15 * H + 15, 16 * H + 16, 17 * H + 17, 18 * H + 18, 19 * H + 19, 20 * H + 20, 21 * H + 21, 22 * H + 22) != 16299400892115L) return 25;
  putchar('q');
  putchar('\n');
  return 0;
}
