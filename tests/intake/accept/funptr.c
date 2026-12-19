/* In the slice since fn-ptr F3a (original work, Apache-2.0): pointers
   to functions of prototyped, non-variadic types whose parameters and
   result are integer types or pointers, at any depth, to an integer
   type or void (a void result too). A function designator decays
   to a pointer to the function (C17 6.3.2.1p4), which a static
   initialiser may name (6.6p9), and a call through the pointer calls it
   (6.5.2.2p1, the type it is called at being the function's own,
   6.5.2.2p9). A null pointer to a function compares unequal to every
   pointer that designates a function (6.3.2.3p3), two null pointers
   compare equal (6.3.2.3p4), and so do pointers to the same function
   (6.5.9p6). A call through a pointer passes all six register
   arguments, and one passes nine, three on the stack (#776; each
   distinct, so a lost or swapped one shows), calls a
   void function, passes and returns an object pointer, and a pointer
   copied whole by __builtin_memcpy calls the same function. */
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

static int twice(int x) { return 2 * x; }
static int neg(int x) { return -x; }

static int counter;
static void bump(int by) { counter += by; }
static int *second(int *a) { return a + 1; }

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
  void (*vf)(int) = bump;
  vf(3);
  vf(4);
  if (counter != 7) return 11;
  int arr[2] = {5, 9};
  int *(*pf)(int *) = second;
  if (*pf(arr) != 9) return 12;
  int (*cp)(int) = 0;
  __builtin_memcpy(&cp, &fp, sizeof cp);
  if (cp != fp || cp(21) != 42) return 13;
  long (*local[2])(long, long) = {mul, 0};
  if (local[1] || local[0](6, 7) != 42 || local[0] != ops[2]) return 7;
  if (sixp(1, 2, 3, 4, 5, 6) != 654321) return 8;
  if (ninep(1, 10, 100, 1000, 10000, 100000, 7, 30, 500) != 774110) return 14;
  putchar('q');
  putchar('\n');
  return 0;
}
