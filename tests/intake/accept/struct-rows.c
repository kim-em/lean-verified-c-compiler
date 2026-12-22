/* In the slice since the arrays-of-structures unblocker (original work,
   Apache-2.0): pointers to arrays of structures and unions (C17
   6.7.6.2p3, 6.5.2.1p3, 6.3.2.1p3). `&a` of a one-dimensional array of
   structures, a pointer to an array of structures as a parameter and a
   local, `(*p)[i].m`, row pointer arithmetic (+ an integer, ++, +=, -
   an integer), a difference, relational and equality comparisons of row
   pointers, conversions to and from `void *` and to `unsigned char *`,
   a structure assignment through row pointers, and one union case
   (`union U (*)[2]`, read through its members under the existing union
   checks). Its output is fixed (struct-rows.stdout, exit 0). */
int putchar(int c);

struct P { int x; long y; char c; };
union U { int i; unsigned int u; };

static struct P store[6];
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
  /* Two rows of three in a one-dimensional array of six (an array of
     arrays of structures as an object is the next PR's), reached through
     a pointer converted from `void *`. */
  void *v = store;
  struct P (*q)[3] = v;
  for (int i = 0; i < 2; i++)
    for (int j = 0; j < 3; j++) { q[i][j].x = i + j; q[i][j].y = i * j; q[i][j].c = 1; }
  line(sum(q, 2));
  struct P (*e)[3] = q + 2;
  line(e - q);
  line(q < e);
  line(q + 2 == e);
  struct P (*w)[3] = q;
  w++;
  line(w[0][2].x);
  w += -1;
  line(w == q);
  w = e - 1;
  line(w[0][1].y);
  q[0][0] = (*p)[2];
  line(q[0][0].y);
  unsigned char *b = (unsigned char *)q;
  line(b[0]);
  gu[0].i = 7; gu[1].u = 5u;
  line(usum(&gu));
  return 0;
}
