/* A signed << of a negative value or past the sign bit, with a count in
   range: GCC's two's complement (docs/C-SEMANTICS.md, c17-137), at 32
   and 64 bits, by << and <<=, the int result widened to long, from a
   promoted unsigned short and signed char, and the value of a <<=
   expression. The shifts are evaluated at run time (#450 covers these
   shifts where the frontend evaluates a constant expression); globals
   keep the main examples data-dependent (original work, Apache-2.0). */
int putchar(int c);

int one = 1, neg = -1, big = 0x7fffffff, half = 0x40000001, nmax = -2147483647, imin = -2147483647 - 1;
long lone = 1, lneg = -1, lmax = 9223372036854775807L, lmin = -9223372036854775807L - 1;
unsigned short us1 = 1, ushi = 0x8001u;
signed char scm1 = -1;
int c0 = 0, c1 = 1, c2 = 2, c31 = 31;
long c63 = 63, c31w = 31;

static int lit_min(void) { return 1 << 31; }
static int lit_neg(void) { return (-1) << 1; }

static int check(void) {
  long w = one << c31;
  if (w != -2147483647L - 1) return 1;
  if ((neg << c1) != -2) return 2;
  if ((neg << c0) != -1) return 3;
  if ((big << c1) != -2) return 4;
  if ((half << c2) != 4) return 5;
  if ((nmax << c1) != 2) return 6;
  if ((imin << c1) != 0) return 7;
  if ((one << 30) != 1073741824) return 8;
  if ((lone << c63) != -9223372036854775807L - 1) return 9;
  if ((lneg << c63) != -9223372036854775807L - 1) return 10;
  if ((lneg << c1) != -2L) return 11;
  int x = 1;
  x <<= 31u;
  if (x != imin) return 12;
  int y = neg;
  y <<= c2;
  if (y != -4) return 13;
  long z = lone;
  z <<= c63;
  if (z != -9223372036854775807L - 1) return 14;
  if ((lmin << c1) != 0) return 18;
  if ((lmax << c1) != -2) return 19;
  if ((ushi << c1) != 65538) return 20;
  if ((scm1 << c1) != -2) return 21;
  if (lit_min() != imin) return 24;
  if (lit_neg() != -2) return 25;
  if (sizeof(1 << 31) != sizeof(int)) return 26;
  long w2 = one << c31w;
  if (w2 != -2147483647L - 1) return 22;
  long wsc = scm1 << c31;
  if (wsc != -2147483647L - 1) return 23;
  long wu = us1 << c31;
  if (wu != -2147483647L - 1) return 15;
  signed char sc = scm1;
  int res = (sc <<= c31);
  if (res != 0 || sc != 0) return 16;
  int v = neg;
  int rv = (v <<= c1);
  if (rv != -2 || v != -2) return 17;
  return 0;
}

int main(void) {
  int r = check();
  if (r == 0) { putchar('o'); putchar('k'); putchar('\n'); }
  return r;
}
