/* In the slice "structures and unions": assignment of structures with
   padding bytes (C17 6.2.6.1p6: on the store they take unspecified
   values; the compiled copy writes zero there). Each destination is
   first filled with 0xa5 through a character view; the sources are
   static objects whose padding GCC emits as zero (C17 6.2.6.1p6 leaves
   it unspecified), so GCC's copy, which keeps the source's bytes, and
   lean-cc's, which zeroes the padding, agree, and a character read of
   the destination's padding after the assignment shows the byte was
   written (VerifiedCC/Bridge/FlatTests.lean `padRun` checks the zeroing
   from a nonzero source). Padding between members, at the end, inside a
   member structure, in an array of structures, and beside a double and
   after a float; a structure assigned to itself, by name and through
   two pointers to it, keeps its members (original work, Apache-2.0). */
int putchar(int c);

struct s { char c; int a; };
struct t { short h; struct s in; long l; char z; };
struct u { struct s v[2]; char e; };
struct f { char k; double d; float x; };

static struct s gs = { 'x', 7 };
static struct t gt = { 3, { 'y', 9 }, 11L, 'q' };
static struct u gu = { { { 'a', 1 }, { 'b', 2 } }, 'e' };
static struct f gf = { 'k', 2.5, 0.75f };

static void hex(unsigned long v) {
  for (int i = 60; i >= 0; i -= 4) {
    unsigned d = (unsigned)(v >> i) & 15u;
    putchar(d < 10 ? '0' + d : 'a' + (d - 10));
  }
  putchar('\n');
}

static void fill(unsigned char *p, unsigned long n) {
  for (unsigned long i = 0; i < n; i++) p[i] = 0xa5;
}

static void bytes(const unsigned char *p, unsigned long n) {
  unsigned long v = 0;
  for (unsigned long i = 0; i < n; i++) {
    v = (v << 8) | p[i];
    if (i % 8 == 7 || i + 1 == n) { hex(v); v = 0; }
  }
}

static void self(struct t *p, struct t *q) {
  *p = *q;
}

int main(void) {
  struct s ds;
  fill((unsigned char *)&ds, sizeof ds);
  ds = gs;
  bytes((const unsigned char *)&ds, sizeof ds);
  hex((unsigned long)ds.c + (unsigned long)ds.a);

  struct t dt;
  fill((unsigned char *)&dt, sizeof dt);
  dt = gt;
  bytes((const unsigned char *)&dt, sizeof dt);

  struct u du;
  fill((unsigned char *)&du, sizeof du);
  du = gu;
  bytes((const unsigned char *)&du, sizeof du);

  struct f df;
  fill((unsigned char *)&df, sizeof df);
  df = gf;
  bytes((const unsigned char *)&df, sizeof df);
  hex((unsigned long)(df.d == 2.5 && df.x == 0.75f));

  dt = dt;
  hex((unsigned long)dt.h);
  hex((unsigned long)dt.in.c);
  hex((unsigned long)dt.in.a);
  hex((unsigned long)dt.l);
  hex((unsigned long)dt.z);
  self(&dt, &dt);
  hex((unsigned long)dt.h);
  hex((unsigned long)dt.in.c);
  hex((unsigned long)dt.in.a);
  hex((unsigned long)dt.l);
  hex((unsigned long)dt.z);
  return 0;
}
