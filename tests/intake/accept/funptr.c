/* In the slice since fn-ptr F3a (original work, Apache-2.0): pointers
   to functions of prototyped, non-variadic types whose parameters and
   result are integers or object pointers. A function designator decays
   to a pointer to the function (C17 6.3.2.1p4), which a static
   initialiser may name (6.6p9), and a call through the pointer calls it
   (6.5.2.2p1, the type it is called at being the function's own,
   6.5.2.2p9). A null pointer to a function compares unequal to every
   pointer to a function (6.3.2.3p3), and pointers to the same function
   compare equal (6.5.9p6). */
int putchar(int c);

static long add(long a, long b) { return a + b; }
static long sub(long a, long b) { return a - b; }
long mul(long a, long b) { return a * b; }
static long mod(long a, long b) { return a % b; }

/* A dispatch table, as rpn's. */
static long (*const ops[4])(long, long) = {add, sub, mul, mod};
int (*fp)(int);
static int (*hook)(int) = 0;

static int twice(int x) { return 2 * x; }
static int neg(int x) { return -x; }

int main(void) {
  if (ops[0](3, 4) != 7 || ops[1](3, 4) != -1 || ops[2](3, 4) != 12 || ops[3](7, 4) != 3) return 1;
  putchar('o');
  if (fp || hook != 0 || fp != hook) return 2;
  fp = twice;
  if (!fp || fp(5) != 10 || (*fp)(6) != 12) return 3;
  putchar('c');
  int (*g)(int) = neg;
  if (g == fp || g(3) != -3) return 4;
  g = fp;
  if (g != fp || g != twice || g == neg) return 5;
  putchar('e');
  int (*h)(int) = fp == twice ? neg : twice;
  if (h(2) != -2) return 6;
  long (*local[2])(long, long) = {mul, 0};
  if (local[1] || local[0](6, 7) != 42 || local[0] != ops[2]) return 7;
  putchar('q');
  putchar('\n');
  return 0;
}
