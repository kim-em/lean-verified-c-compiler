/* In the slice "all the integer types": every standard integer type but
   _Bool, their conversions, promotions and usual arithmetic conversions,
   modular unsigned arithmetic, shifts, division, suffixed constants,
   sizeof, pointer arithmetic scaled by the element size, narrow
   parameters and results, and globals of every width (original work,
   Apache-2.0). */
int putchar(int c);

char gc = 'A';
signed char gsc = -5;
unsigned char guc = 250;
short gs = -1234;
unsigned short gus = 60000;
unsigned gu = 4000000000u;
long gl = -9000000000L;
unsigned long gul = 18000000000000000000UL;
long long gll = -3LL;
unsigned long long gull = 0xFFFFFFFFFFFFFFFFULL;
char gbuf[5] = { 1, 2, 3, 4, 5 };
short gsa[3] = { -1, 2, -3 };
long *glp = &gl;

static unsigned long h = 1469598103934665603UL;

static void mix(unsigned long v) {
  h = (h ^ v) * 1099511628211UL;
}

static void hex(unsigned long v) {
  int i = 60;
  while (i >= 0) {
    unsigned d = (unsigned)(v >> i) & 15u;
    putchar(d < 10 ? '0' + d : 'a' + (d - 10));
    i -= 4;
  }
  putchar('\n');
}

static signed char sc_id(signed char x) { return x; }
static unsigned char uc_add(unsigned char a, unsigned char b) { return a + b; }
static short sh_neg(short x) { return -x; }
static unsigned short us_mul(unsigned short a, unsigned short b) { return a * b; }
static long l_sub(long a, long b) { return a - b; }
static unsigned long long ull_shift(unsigned long long a, int n) { return a << n; }
static char c_of(int x) { return (char)x; }

int main(void) {
  char c = gc;
  unsigned char uc = guc;
  short s = gs;
  unsigned short us = gus;
  unsigned u = gu;
  long l = gl;
  unsigned long ul = gul;
  long long ll = gll;
  unsigned long long ull = gull;
  int i = 0;
  char *cp = gbuf;
  short *sp = gsa;
  mix(c); mix(uc); mix(s); mix(us); mix(u); mix(l); mix(ul); mix(ll); mix(ull);
  /* Promotions: char and short arithmetic in int. */
  mix(c + c); mix(uc + uc); mix(s * s); mix(us * 2);
  /* Usual arithmetic conversions: signed against unsigned. */
  mix(-1 < 1u); mix(-1L < 1u); mix(-1 < 1UL); mix(u + 1); mix(u * 3u);
  mix(l / 7); mix(l % 7); mix(ul / 3); mix(ul % 1000); mix(-7 / 2); mix(-7 % 2);
  /* Unsigned arithmetic is modular. */
  mix(u + u); mix(0u - 1u); mix(ull + 1); mix(ul * ul);
  /* Out-of-range conversion to a signed type (GCC: modulo 2^N). */
  mix((signed char)200); mix((short)70000); mix((int)u); mix((char)-129);
  mix((unsigned char)-1); mix((unsigned short)-1); mix((long)ul); mix((int)l);
  /* Shifts with operands of different types. */
  mix(1L << 40); mix(u >> 31); mix(l >> 3); mix(c << 2); mix(1u << s % 31u);
  mix(ull >> 63); mix(us >> 3L);
  /* Compound assignment and ++/-- on narrow types (computed in int). */
  c += 100; uc += 10; s -= 30000; us *= 3; c++; --uc; s--; ++us;
  c >>= 1; uc <<= 1; s |= 7; us ^= 0x5555; u -= 5u; l *= -3; ul += l; ll %= 2;
  mix(c); mix(uc); mix(s); mix(us); mix(u); mix(l); mix(ul); mix(ll);
  /* sizeof and pointer arithmetic scaled by the element size. */
  mix(sizeof(char) + sizeof(short) * 10 + sizeof(int) * 100 + sizeof(long) * 1000 + sizeof(long long) * 10000);
  mix(sizeof gbuf + sizeof gsa);
  mix(*(cp + 3)); mix(*(sp + 2)); mix(cp[4]); sp++; mix(*sp); cp += 2; mix(*cp);
  mix(*glp); *glp = 5; mix(gl);
  /* Narrow parameters and results. */
  mix(sc_id(-100)); mix(uc_add(200, 100)); mix(sh_neg(-32768)); mix(us_mul(300, 300));
  mix(l_sub(5, 9)); mix(ull_shift(3, 62)); mix(c_of(300)); mix(c_of(-1));
  /* Comparisons of every type. */
  mix(c < uc); mix(s > us); mix(u >= ul); mix(l <= ll); mix(ull == gull); mix(uc != 0);
  /* Unary operators. */
  mix(-c); mix(~uc); mix(-s); mix(~us); mix(-u); mix(~l); mix(-ul); mix(!ll);
  while (i < 20) {
    unsigned char k = (unsigned char)(i * 37);
    signed char m = (signed char)(i * 29);
    mix(k + m); mix(k * m); mix((unsigned char)(k - m));
    i++;
  }
  hex(h);
  return (int)(h & 63);
}
