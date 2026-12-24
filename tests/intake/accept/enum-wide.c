/* In the slice since docs/design/ENUMS.md E3b (original work,
   Apache-2.0): GNU enumerations with a constant outside the range of
   `int`, against C17 6.7.2.2p2, compared with gcc. `enum big`'s
   compatible type is `unsigned long`, `enum neg`'s is `long` (a negative
   constant and one above INT_MAX). Static and automatic objects, an
   array, an enumerated member of a structure and its assignment, a pointer to
   one, ++, -- and compound assignment, parameters, results and calls at
   each compatible kind (a negative `long` one and `0xFFFFFFFF` as `enum q`,
   compatible with `unsigned int`), a `__builtin_memcpy` length,
   a switch, comparisons, conversions to and from integer types and to
   double, and sizeof. Nothing here depends on the type of a constant
   that fits `int` (GCC 14 gives it the enumerated type, GCC 11 `int`;
   tests/gcc14/enum-wide-typing.c has those), so gcc 11 and 14 print the
   same. Prints with putchar only. */
int putchar(int c);

enum big { ZERO = 0, ONE = 1, HUGE = 1UL << 40, TOP = 0xFFFFFFFFFFFFFFFFUL };
enum neg { NLOW = -3, NHIGH = 0x80000000u };
enum q { QA = 0xFFFFFFFFu };
enum cnt { C3 = 3, CW = 1UL << 40 };

struct rec { int tag; enum big b; enum neg n[2]; };

/* A unit with such an enumeration has the driver's strict static
   initialisers (Driver/BoolInit.lean, `scopeHazard`): no identifier, so
   the constants are spelled as integers here. */
enum big gb = 1UL << 40;
static enum neg gn[2] = { -3, 0x80000000L };
static struct rec gr = { 7, 0xFFFFFFFF00000001UL, { 0x80000000L, -3 } };

static void put_u(unsigned long v) {
  char buf[20];
  int i = 0;
  do { buf[i++] = (char)('0' + v % 10); v /= 10; } while (v != 0);
  while (i > 0) putchar(buf[--i]);
}
static void put_l(long v) {
  if (v < 0) { putchar('-'); put_u(0UL - (unsigned long)v); } else put_u((unsigned long)v);
}
static void sp(void) { putchar(' '); }

static enum big next(enum big b) { return b + 1; }
static long take(enum neg n, enum big b) { return (long)n + (long)(b >> 40); }
static enum neg back(enum neg n) { return n; }
static enum q qid(enum q x) { return x; }
static int which(enum big b) {
  switch (b) {
  case ZERO: return 0;
  case ONE: return 1;
  case HUGE: return 2;
  case TOP: return 3;
  default: return 9;
  }
}

int main(void) {
  enum big b = gb;
  b++;
  put_u(b); sp();
  b = next(TOP);
  put_u(b); sp();
  enum neg n = gn[0];
  n--;
  put_l(n); sp();
  put_l(gn[1]); sp();
  put_l(take(gr.n[1], gb)); sp();
  struct rec r;
  r = gr;
  put_u(r.b); sp(); put_l(r.n[1]); sp();
  r.b = HUGE;
  gr.b = ONE;
  put_u(r.b); put_u(gr.b); sp();
  enum big *p = &gr.b;
  *p += HUGE;
  put_u(gr.b); sp();
  putchar('0' + which(ZERO)); putchar('0' + which(ONE)); putchar('0' + which(HUGE));
  putchar('0' + which(TOP)); putchar('0' + which(next(ONE))); sp();
  put_u(sizeof(enum big)); put_u(sizeof(enum neg)); put_u(sizeof gr); sp();
  putchar('0' + (gb > ONE)); putchar('0' + (n < NHIGH)); putchar('0' + (r.n[0] == NHIGH)); sp();
  enum big arr[3] = { [1] = TOP };
  put_u(arr[0]); sp(); put_u(arr[1]); sp();
  double d = HUGE;
  put_u((unsigned long)(d * 2)); sp();
  enum big e = (enum big)(d / 4);
  put_u(e); sp();
  put_l((long)(int)HUGE); sp();
  int i = (int)NHIGH;
  put_l(i); sp();
  put_l(back(NLOW)); sp(); put_l(back(n)); sp();
  put_u(qid(QA)); sp(); put_u(qid(QA) + 1UL); sp();
  unsigned char src[5] = { 1, 2, 3, 4, 5 }, dst[5] = { 9, 9, 9, 9, 9 };
  __builtin_memcpy(dst, src, C3);
  for (int k = 0; k < 5; k++) putchar('0' + dst[k]);
  putchar('\n');
  return 0;
}
