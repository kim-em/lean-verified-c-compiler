/* In the slice since fn-ptr F3c (original work, Apache-2.0): pointers to
   functions whose parameters and results are `float` or `double` (C17
   6.7.6.3; the values pass in %xmm registers, psABI §3.2.3). Quake's
   byte-order hooks (`float (*BigFloat)(float)`, chosen at run time and
   called; here the swap is a negation), a table of `double (*)(double)`, a mixed signature (INTEGER
   and SSE arguments counted apart: an `int` after two `double`s), a
   `float` result widened by the caller, a function pointer of such a
   type as a parameter, a result and a structure member, eight SSE
   arguments (the most the slice passes, Slice.maxSseArgs) through a
   pointer, and a conversion to another function pointer type and back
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
static double sum8(double a, double b, double c, double d, double e, double f, double g, double h) {
  return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h;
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
  int big = 0;
  double (*m)(double, double, int) = mix;
  float (*t)(float) = third;
  double (*(*pk)(int))(double) = pick;
  double (*s8)(double, double, double, double, double, double, double, double) = sum8;
  struct hooks h = { fsame, mix, 7 };
  long (*erased)(long);
  if (big) { BigFloat = fsame; LittleFloat = fswap; }
  else { BigFloat = fswap; LittleFloat = fsame; }
  put((long)LittleFloat(2.5f) + (long)(BigFloat(BigFloat(-6.0f))));
  put((long)(tab[0](9.0) * 10) + (long)tab[1](4.5) + (long)tab[2](-3.0));
  put((long)m(1.5, 0.25, 4) + (long)(h.step(2.0, 0.5, 3) * 10) + h.tag);
  put((long)(t(9.0f) * 100));
  put((long)apply(sq, 1.5 * 4) + (long)apply(pick(1), 21.0) + (long)pk(0)(84.0));
  put((long)s8(1, 2, 3, 4, 5, 6, 7, 8));
  put((long)(h.conv(0.75f) * 4) + (BigFloat == fswap) + 10 * (h.conv != third));
  erased = (long (*)(long))sq;
  put((long)((double (*)(double))erased)(12.0));
  return 0;
}
