/* In the slice since the arrays-of-structures unblocker (original work,
   Apache-2.0): pointers to arrays of structures and unions (C17
   6.7.6.2p3, 6.5.2.1p3, 6.3.2.1p3). `&a` of a one-dimensional array of
   structures, a pointer to an array of structures as a parameter, a
   result and a local, `(*p)[i].m` and `p[i][j].m`, row pointer
   arithmetic (+ an integer, ++, +=, - an integer), a difference,
   relational and equality comparisons of row pointers (true and false),
   a row pointer's round trip through `void *` and its conversion to
   `unsigned char *`, a structure assignment through row pointers, and
   one union case (`union U (*)[2]`, read through its members under the
   existing union checks). The two-dimensional array the rows point into
   is the gcc-built companion's (accept-env/struct-rows.c); such an array
   as an object of the unit is in since PR 2 (struct-rows-objects.c). Its output is fixed
   (struct-rows.stdout, exit 0). */
int putchar(int c);

struct P { int x; long y; char c; };
union U { int i; unsigned int u; };

/* The companion's `struct P env_rows[2][3]`, by its first row. */
struct P (*env_rows(void))[3];

static struct P row[3];
static union U gu[2];

static void put_long(long v) {
  if (v < 0) { putchar('-'); v = -v; }
  if (v >= 10) put_long(v / 10);
  putchar('0' + (int)(v % 10));
}

static void line(long v) { put_long(v); putchar('\n'); }

static long sum(struct P (*r)[3], int n) {
  long s = 0;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < 3; j++) s += r[i][j].x + r[i][j].y + r[i][j].c;
  return s;
}

static long usum(union U (*r)[2]) { return (*r)[0].i + (long)(*r)[1].u; }

int main(void) {
  struct P (*p)[3] = &row;
  for (int j = 0; j < 3; j++) { (*p)[j].x = j; (*p)[j].y = 10 * j; (*p)[j].c = (char)(j + 1); }
  line(sum(p, 1));
  struct P (*q)[3] = env_rows();
  for (int i = 0; i < 2; i++)
    for (int j = 0; j < 3; j++) { q[i][j].x = i + j; q[i][j].y = i * j; q[i][j].c = 1; }
  line(sum(q, 2));
  struct P (*e)[3] = q + 2;
  line(e - q);
  line(q < e);
  line(e < q);
  line(q + 2 == e);
  line(q == e);
  struct P (*w)[3] = q;
  w++;
  line(w[0][2].x);
  w += -1;
  line(w == q);
  w = e - 1;
  line(w[0][1].y);
  void *v = w;
  struct P (*back)[3] = v;
  line(back == w);
  line(back[0][2].y);
  q[0][0] = (*p)[2];
  line(q[0][0].y);
  unsigned char *b = (unsigned char *)q;
  line(b[0]);
  gu[0].i = 7; gu[1].u = 5u;
  line(usum(&gu));
  return 0;
}
