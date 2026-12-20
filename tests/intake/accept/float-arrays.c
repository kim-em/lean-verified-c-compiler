/* In the slice since #869: arrays of float and double and pointers to
   them, compared with gcc (original work, Apache-2.0). Element reads and
   writes, pointer arithmetic, subtraction and comparison, a pointer to a
   row of a two-dimensional array, a structure's floating array member,
   pointers passed to and returned from foreign code (float-arrays.c in
   accept-env) in both directions, for both pointer types, a float's
   bytes through unsigned char *, and bytes written as characters into a
   declared double and read back as that double (C17 6.2.6.1p4, 6.5p7).
   The bits of a signalling NaN with a payload and of -0.0, as double
   and as float, are kept through typed element copies (docs/design/FLOATS.md, F9) and through
   __builtin_memcpy (C17 6.2.6.1p4), and a partly initialised static
   array's omitted element is +0.0. Every pointer stays within, or
   one past, the array it was formed from, and only elements are
   dereferenced. Prints with putchar only, so that it also
   links freestanding. */
int putchar(int c);
void env_fill(double *p, int n);
double env_sum(double *p, int n);
float *env_pick(float *a, int i);
double *env_last(double *p, int n);
double env_cb(double *p, int n);

/* Called back from the foreign component with pointers to a double and
   a float array, returning pointers into them and reading a float
   element. */
double *unit_mid(double *p, int n) { return p + n / 2; }
float unit_get(float *p, int i) { return p[i]; }
float *unit_at(float *p, int i) { return p + i; }

static double g[4] = {0.5, 1.25, -2.0};
static float m[2][3] = {{1.0f, 2.0f, 3.0f}, {4.0f, 5.0f, 6.0f}};
struct S { int tag; double a[3]; };

static void hex(const unsigned char *b, int n) {
  for (int i = n - 1; i >= 0; i--) {
    putchar("0123456789abcdef"[b[i] >> 4]);
    putchar("0123456789abcdef"[b[i] & 15]);
  }
  putchar('\n');
}

static void num(int v) {
  if (v < 0) { putchar('-'); v = -v; }
  if (v >= 10) num(v / 10);
  putchar('0' + v % 10);
}

static double total(double *p, double *end) {
  double s = 0.0;
  while (p < end) s += *p++;
  return s;
}

int main(void) {
  double a[5];
  for (int i = 0; i < 5; i++) a[i] = i * 0.5;
  a[4] += g[1];
  num((int)(total(a, a + 5) * 100.0)); putchar('\n');
  num((int)(&a[4] - &a[1])); putchar('\n');

  float (*row)[3] = m;
  row[1][2] *= 2.0f;
  float *pm = m[1];
  num((int)(pm[2] + row[0][1])); putchar('\n');

  struct S s = {7, {1.5, 2.5, 3.5}};
  double *sa = s.a;
  sa[2] = sa[0] + s.a[1];
  num((int)(s.a[2] * 10.0)); putchar('\n');

  double e[3];
  env_fill(e, 3);
  num((int)(env_sum(e, 3) * 4.0)); putchar('\n');
  num((int)(*env_last(e, 3) * 4.0)); putchar('\n');
  float *pk = env_pick(m[1], 1);
  *pk = -1.5f;
  num((int)(m[1][1] * 2.0f)); putchar('\n');
  num((int)(env_cb(a, 5) * 10.0)); putchar('\n');

  float one = 1.0f;
  float fa[1] = {one};
  hex((const unsigned char *)fa, 4);

  double nz[2];
  unsigned char *b = (unsigned char *)nz;
  for (int i = 0; i < 7; i++) b[i] = (unsigned char)(0x11 * (i + 1));
  b[7] = 0x7f;
  b[6] = 0xf7;
  nz[1] = -0.0;
  double cp[2];
  cp[0] = nz[0];
  cp[1] = nz[1];
  hex((const unsigned char *)cp, 8);
  hex((const unsigned char *)&cp[1], 8);
  double mc[2];
  __builtin_memcpy(&mc, &nz, sizeof nz);
  hex((const unsigned char *)&mc, sizeof mc);
  num(mc[0] != mc[0]); putchar('\n');
  num(mc[1] == 0.0); putchar('\n');

  /* The same at float: a signalling NaN with a payload, 0x7fa12345,
     and -0.0f, through typed element copies. */
  float nf[2];
  unsigned char *c = (unsigned char *)&nf[0];
  c[0] = 0x45; c[1] = 0x23; c[2] = 0xa1; c[3] = 0x7f;
  nf[1] = -0.0f;
  float cf[2];
  cf[0] = nf[0];
  cf[1] = nf[1];
  hex((const unsigned char *)&cf, sizeof cf);

  /* g's omitted element is +0.0 (C17 6.7.9p10, p21). */
  hex((const unsigned char *)&g[3], sizeof g[3]);
  return 0;
}
