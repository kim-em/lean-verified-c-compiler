/* In the slice since fn-ptr F3d (original work, Apache-2.0): pointers to
   variadic functions of the unit (C17 6.7.6.3p9) and calls through them.
   The varargs builtins are outside the slice, so the callees read only
   their named parameters; the trailing arguments are passed all the same
   (6.5.2.2p7), and the named ones must arrive in place around them. A
   pointer chosen at run time between two definitions; a seventh named
   parameter, the first on the stack, below trailing INTEGER arguments
   (psABI §3.2.3); eight SSE arguments, named and trailing; 22 arguments
   in all; a named `double` among the INTEGER ones; a `void` one chosen
   at run time, its callee's writes observed; such a pointer as a
   parameter, a result and a structure member; equality of two pointers
   to one function obtained apart (6.5.9p6); and a conversion to another
   function pointer type and back before the call (6.3.2.3p8). */
int putchar(int c);

static long va1(int a, double d, int b, ...) { return 1000L * a + (long)(d * 4.0) + b; }
static long va2(int a, double d, int b, ...) { return 100L * b + (long)(d * 2.0) - a; }
static long vseven(long a, long b, long c, long d, long e, long f, long g, ...) {
  return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g;
}
static int vone(int a, ...) { return a + 1; }
static int seen;
static void vlog(int a, ...) { seen = seen * 10 + a; }
static void vlog5(int a, ...) { seen = seen * 10 + a + 5; }
static long (*pickv(int i))(int, double, int, ...) { return i ? va2 : va1; }
static long callv(long (*p)(int, double, int, ...), int x) { return p(x, 0.5, x + 1, 9, 9.0); }
struct hooks { int (*one)(int, ...); long (*fix)(int, double, int, ...); };

static void put(long v) {
  char b[24];
  int i = 0;
  if (v < 0) { putchar('-'); v = -v; }
  do { b[i++] = (char)('0' + v % 10); v /= 10; } while (v);
  while (i) putchar(b[--i]);
  putchar('\n');
}

int main(void) {
  int i;
  long (*p)(int, double, int, ...);
  long (*s7)(long, long, long, long, long, long, long, ...) = vseven;
  int (*o)(int, ...) = &vone;
  struct hooks h = { vone, va1 };
  void (*erased)(void);
  void (*lg)(int, ...);
  for (i = 0; i < 2; i++) {
    p = pickv(i);
    put(p(3, 2.5, 7));
    put(p(3, 2.5, 7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10));
    put(p(4, 0.25, 5, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0));
    lg = i ? vlog5 : vlog;
    lg(i + 1, 2.0, "s");
    lg(3);
  }
  put(seen);
  put(s7(1, 2, 3, 4, 5, 6, 7, 99L, 98L, 97L, 1.5));
  put(s7(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22));
  put(o(41) + o(1, 2, 3) + h.one(10, "x") + h.fix(1, 1.0, 1, &i));
  put(callv(va1, 2) + callv(pickv(1), 3));
  put((p == va2) + 10 * (pickv(0) == h.fix) + 100 * (o == h.one) + 1000 * (pickv(0) == p));
  erased = (void (*)(void))va2;
  put(((long (*)(int, double, int, ...))erased)(5, 1.0, 6, 2, 3.0));
  return 0;
}
