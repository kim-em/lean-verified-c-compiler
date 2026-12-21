/* In the slice since #870: qualified floating types (const and restrict,
   not volatile), compared with gcc (original work, Apache-2.0). Const
   double and const float globals, arrays, locals and parameters; reads
   through pointers to const double and const float, a restrict one
   included; the implicit qualification conversion from double * to
   const double * (C17 6.3.2.3p2) and an explicit cast removing const
   from a pointer to an object not defined const, written through
   (6.7.3p6 does not apply); floating members read through a pointer to
   a const structure; pointers to const floating types, and named const
   floating parameters, passed to and returned from foreign code
   (float-quals.c in accept-env) in both directions, the pointers passed
   back into the unit's callbacks pointing into the unit's own arrays;
   function results declared const double and const float, in both
   directions; &*p of a null pointer to const double, and &a[N] beside
   a + N for a const double array of N elements; a row of a const double
   array of arrays read through p + 1 of a const double (*)[3]; a NaN's and -0.0's
   bits kept through a const object (the NaN's payload fixed by its bytes). Prints the bits with putchar only,
   so that it also links freestanding. */
int putchar(int c);
double env_dot(const double *a, const double *b, int n);
const float *env_max(const float *p, int n);
double env_scale(const double x, const float k);
double env_cb(const double *t, const double *u);
const double env_cq(const double x);
void env_set(double *p, int i, double v);

/* Called back from the foreign component. */
double unit_head(const double *p) { return *p; }
float unit_twice(const float x) { return x + x; }
const double *unit_tail(const double *p, int n) { return p + n - 1; }
double unit_half(const double x) { const double h = x * 0.5; return h; }
const float unit_cq(const float x) { return x - 1.0f; }

static const double cg[4] = {0.5, 1.25, -2.0, 4.0};
const float cf[3] = {1.5f, -0.25f, 2.75f};
static const double cnegz = -0.0;
/* The arrays env_cb passes back into the callbacks. */
static const double cbt[2] = {3.5, -1.0};
static const double cbu[3] = {0.125, 0.25, 8.0};
static const double rows[2][3] = {{1.0, 2.0, 3.0}, {4.0, 5.0, 6.5}};
struct P { double x; float y; };
static const struct P cp = {6.5, -3.0f};

static void hex(unsigned long long v, int digits) {
  for (int i = digits - 1; i >= 0; i--) {
    int d = (int)((v >> (4 * i)) & 15);
    putchar(d < 10 ? '0' + d : 'a' + d - 10);
  }
  putchar('\n');
}

static unsigned long long dbits(double d) {
  unsigned long long u = 0;
  const unsigned char *s = (const unsigned char *)&d;
  for (int i = 7; i >= 0; i--) u = (u << 8) | s[i];
  return u;
}

static unsigned long long fbits(float f) {
  unsigned long long u = 0;
  const unsigned char *s = (const unsigned char *)&f;
  for (int i = 3; i >= 0; i--) u = (u << 8) | s[i];
  return u;
}

static double sum(const double *restrict p, int n) {
  double s = 0.0;
  for (int i = 0; i < n; i++) s += p[i];
  return s;
}

static double member_sum(const struct P *p) { return p->x + p->y; }

static const double *self(const double *p) { return &*p; }

int main(void) {
  double w[4] = {1.0, 2.0, 3.0, 4.0};
  const double *cw = w;
  hex(dbits(sum(cg, 4)), 16);
  hex(dbits(sum(cw, 4)), 16);
  hex(dbits(env_dot(cg, w, 4)), 16);
  hex(fbits(*env_max(cf, 3)), 8);
  hex(dbits(env_scale(cg[1], cf[1])), 16);
  hex(dbits(env_cb(cbt, cbu)), 16);
  hex(dbits(env_cq(cg[1])), 16);
  const double k = cg[2] * 2.5;
  const float kf = cf[0] / 4.0f;
  hex(dbits(k), 16);
  const double ka[2] = {k, k + 1.0};
  hex(dbits(ka[1]), 16);
  hex(fbits(kf), 8);
  double *back = (double *)cw;
  back[3] = -0.5;
  hex(dbits(*(cw + 3)), 16);
  env_set(w, 0, 0.375);
  hex(dbits(cw[0]), 16);
  hex(dbits(cnegz), 16);
  hex(dbits(member_sum(&cp)), 16);
  putchar('0' + (self(0) == 0));
  putchar('0' + (self(cg + 1) == cg + 1));
  putchar('0' + (&cg[4] == cg + 4));
  putchar('\n');
  const double (*rp)[3] = rows;
  hex(dbits((*(rp + 1))[2] - (*rp)[1]), 16);
  /* A quiet NaN with a payload, written as bytes, copied into a const
     object and read back: its bits are kept (FLOATS.md, F9). */
  double src = 0.0;
  unsigned char *sb = (unsigned char *)&src;
  unsigned long long nb = 0x7ff8000000000123ULL;
  for (int i = 0; i < 8; i++) sb[i] = (unsigned char)(nb >> (8 * i));
  const double nan_copy = src;
  hex(dbits(nan_copy), 16);
  return 0;
}
