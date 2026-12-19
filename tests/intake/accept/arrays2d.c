/* In the slice since aggregates PR C (original work, Apache-2.0): arrays
   of arrays and pointers to arrays (C17 6.7.6.2p3, 6.5.2.1p3, 6.3.2.1p3).
   Static arrays of arrays with initialisers (const and not, of integer
   and pointer elements, three dimensions); automatic ones without an
   initialiser, filled by loops; pointers to arrays as parameters and
   locals, `(*p)[i][j]`, a row's decay, row pointer arithmetic (++, +=,
   - an integer), a difference, a relational and an equality comparison
   of row pointers, conversions to and
   from `void *` and from `unsigned char *` (as tiny-AES-c's `(state_t
   *)buf`), `&a` and `sizeof`. Its output is fixed (arrays2d.stdout, exit
   0). */
int putchar(int c);

typedef unsigned char state_t[4][4];

static const unsigned int tab[2][3] = { { 1, 2, 3 }, { 4, 5, 6 } };
static int cube[2][2][2] = { { { 1, 2 }, { 3, 4 } }, { { 5, 6 }, { 7, 8 } } };
static int one = 1, two = 2;
static int *ptrs[2][2] = { { &one, &two }, { &two, &one } };
long grid[3][4];

static void put_long(long v) {
  if (v < 0) { putchar('-'); v = -v; }
  if (v >= 10) put_long(v / 10);
  putchar('0' + (int)(v % 10));
}

static void line(long v) { put_long(v); putchar('\n'); }

/* A parameter of pointer-to-array-of-arrays type, as tiny-AES-c's. Its
   call views the flat buffer buf[16] as a state_t, which no declaration
   there makes an array of that type: defined in the model, whose row
   bounds and decays are the whole object's (docs/C-SEMANTICS.md,
   c17-104), and compared with GCC's behaviour, not a C17 guarantee. */
static void xor_state(state_t *s, const unsigned char *k) {
  unsigned char i, j;
  for (i = 0; i < 4; ++i)
    for (j = 0; j < 4; ++j)
      (*s)[i][j] ^= k[i * 4 + j];
}

static long sum_rows(const unsigned int (*r)[3], int n) {
  long t = 0;
  int i, j;
  for (i = 0; i < n; i++)
    for (j = 0; j < 3; j++) t += r[i][j];
  return t;
}

static int trace(int m[][2]) { return m[0][0] + m[1][1]; }

/* A row pointer as a result. */
static int (*next_row(int (*p)[3]))[3] { return p + 1; }

/* Static rows from string literals (C17 6.7.9p14, p21). */
static char words[2][4] = { "ab", "cd" };

/* A row pointer's stride is a row's size, 12 bytes for int (*)[3]:
   p + 1, q - p, sizeof *p and p[1][0]. */
static int m3[3][3] = { { 0, 1, 2 }, { 3, 4, 5 }, { 6, 7, 8 } };
/* An automatic structure whose omitted member holds an array of arrays:
   its zero step ends at the member (C17 6.7.9p10, p21). */
struct S { int m[2][3]; };
struct T { struct S s; int x; };

static void strides(int (*p)[3], int (*q)[3]) {
  line((void *)(p + 1) == (void *)((char *)&m3 + 3 * sizeof(int)));
  line(q - p);
  line((long)sizeof *p);
  line(p[1][0]);
}

int main(void) {
  int i, j;
  unsigned char buf[16];
  int a[3][2];
  const unsigned int (*r)[3] = tab;
  const unsigned int (*e)[3] = tab + 2;
  void *v;
  int (*c)[2][2] = cube;

  for (i = 0; i < 16; i++) buf[i] = (unsigned char)i;
  {
    unsigned char key[16];
    for (i = 0; i < 16; i++) key[i] = (unsigned char)(3 * i);
    xor_state((state_t *)buf, key);
  }
  for (i = 0; i < 16; i++) put_long(buf[i]), putchar(i == 15 ? '\n' : ' ');

  for (i = 0; i < 3; i++)
    for (j = 0; j < 2; j++) a[i][j] = 10 * i + j;
  line(a[2][1]);
  line(trace(a));
  line(trace(a + 1));
  line(*a[1]);
  line(sizeof a);
  line(sizeof a[0]);

  line(sum_rows(tab, 2));
  line(sum_rows(r + 1, 1));
  line(e - r);
  line(r < e);
  line((r[1] + 3) - r[1]);
  r++;
  line((*r)[2]);
  r = r - 1;
  line(r == tab);
  r += 1;
  line((*r)[0]);
  r += -1;
  line((*r)[0]);
  line(**r);

  v = (void *)tab;
  r = (const unsigned int (*)[3])v;
  line(r[1][1]);

  line(c[1][1][0]);
  line(cube[1][0][1] + *cube[0][1]);
  line(trace(cube[1]));

  line(*ptrs[0][1] + *ptrs[1][1]);

  strides(m3, m3 + 2);
  line(next_row(m3)[0][1] + (*next_row(next_row(m3)))[2]);
  line(words[1][0]);
  line(words[1][2] + words[1][3] + words[0][1]);
  {
    struct T t = { .x = 1 };
    line(t.s.m[1][2] + t.x);
  }

  for (i = 0; i < 3; i++)
    for (j = 0; j < 4; j++) grid[i][j] = i * j;
  {
    long (*g)[3][4] = &grid;
    line((*g)[2][3]);
    line((long)(((char *)g + sizeof *g) - (char *)g));
    line((g + 1) - g);
  }
  return 0;
}
