/* In the slice since fn-ptr F3c (original work, Apache-2.0): pointers to
   functions whose parameters and results are `float` or `double` (C17
   6.7.6.3; the values pass in %xmm registers, psABI §3.2.3). Quake's
   byte-order hooks (`float (*BigFloat)(float)`, chosen at run time and
   called; here the swap is a negation; both selections), a table of
   `double (*)(double)`, a mixed signature (INTEGER and SSE arguments
   counted apart: an `int` after two `double`s), a `float` result
   converted to `double` by the caller (6.3.1.5p1), a discarded floating
   result (6.3.2.2p1) of a call made for its side effect, a function pointer of such a
   type as a parameter, a result (of a direct call: a call through a
   pointer to a function returning one is refused since #1404,
   reject/fnptr-fnptr-result.c) and a structure member, eight SSE
   arguments (the most the slice passes, Slice.maxSseArgs) through a
   pointer, alone and among fourteen `int`s (22 parameters, the most a
   call passes, Slice.maxCallArgs; each argument weighted by its
   position), equality of pointers to the same function obtained apart
   (6.5.9p6), and a conversion to another function pointer type and back
   before the call (6.3.2.3p8). */
int putchar(int c);

static float fsame(float x) { return x; }
static float fswap(float x) { return -x; }
float (*BigFloat)(float);
float (*LittleFloat)(float);

static double half(double x) { return x / 2; }
static double twice(double x) { return x * 2; }
static double sq(double x) { return x * x; }
static double (*const tab[3])(double) = { half, twice, sq };

static double mix(double a, double b, int n) { return a * n + b; }
static float third(float a) { return a / 3.0f; }
static double apply(double (*f)(double), double x) { return f(x); }
static double (*pick(int i))(double) { return i ? twice : half; }
static int hits;
static double bump(double x) { hits = hits + 1; return x * 3; }
static double sum8(double a, double b, double c, double d, double e, double f, double g, double h) {
  return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h;
}
static long wide(int a1, double d1, int a2, double d2, int a3, double d3, int a4, double d4,
                 int a5, double d5, int a6, double d6, int a7, double d7, int a8, double d8,
                 int a9, int a10, int a11, int a12, int a13, int a14) {
  return a1 + 2 * a2 + 3 * a3 + 4 * a4 + 5 * a5 + 6 * a6 + 7 * a7 + 8 * a8 + 9 * a9
         + 10 * a10 + 11 * a11 + 12 * a12 + 13 * a13 + 14 * a14
         + (long)(1000 * (d1 + 2 * d2 + 3 * d3 + 4 * d4 + 5 * d5 + 6 * d6 + 7 * d7 + 8 * d8));
}
struct hooks { float (*conv)(float); double (*step)(double, double, int); int tag; };

static void put(long v) {
  char b[24];
  int i = 0;
  if (v < 0) { putchar('-'); v = -v; }
  do { b[i++] = (char)('0' + v % 10); v /= 10; } while (v);
  while (i) putchar(b[--i]);
  putchar('\n');
}

int main(void) {
  int big;
  double (*m)(double, double, int) = mix;
  float (*t)(float) = third;
  double (*s8)(double, double, double, double, double, double, double, double) = sum8;
  struct hooks h = { fsame, mix, 7 };
  long (*w)(int, double, int, double, int, double, int, double, int, double, int, double,
            int, double, int, double, int, int, int, int, int, int) = wide;
  long (*erased)(long);
  for (big = 0; big < 2; big++) {
    if (big) { BigFloat = fsame; LittleFloat = fswap; }
    else { BigFloat = fswap; LittleFloat = fsame; }
    put((long)LittleFloat(2.5f) + 10 * (long)BigFloat(-6.0f) + 1000 * (long)(BigFloat(BigFloat(-7.0f))));
  }
  put((long)(tab[0](9.0) * 10) + (long)tab[1](4.5) + (long)tab[2](-3.0));
  put((long)m(1.5, 0.25, 4) + (long)(h.step(2.0, 0.5, 3) * 10) + h.tag);
  put((long)(t(9.0f) * 100));
  put((long)((double)t(1.0f) * 1e9));
  {
    double (*b)(double) = bump;
    (void)b(1.0);
    b(2.0);
    put(hits);
  }
  put((long)apply(sq, 1.5 * 4) + (long)apply(pick(1), 21.0) + (long)pick(0)(84.0));
  put((long)s8(1, 2, 3, 4, 5, 6, 7, 8));
  put((long)(h.conv(0.75f) * 4) + (BigFloat == fswap) + 10 * (h.conv != third));
  put(w(1, 1.0, 2, 2.0, 3, 3.0, 4, 4.0, 5, 5.0, 6, 6.0, 7, 7.0, 8, 8.0, 9, 10, 11, 12, 13, 14));
  put((BigFloat == h.conv) + 10 * (pick(1) == tab[1]) + 100 * (pick(0) == tab[0]) + 1000 * (pick(0) == tab[1]));
  erased = (long (*)(long))sq;
  put((long)((double (*)(double))erased)(12.0));
  return 0;
}
