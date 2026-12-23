/* Function pointers (fn-ptr F3a) meet arrays of arrays (aggregates PR C)
   (original work, Apache-2.0): a static and an automatic array of arrays
   of function pointers, pointers to their rows (`int (*(*p)[3])(int)`),
   and calls through an element, `p[i][j](x)` and `(*p)[j](x)` (C17
   6.7.6.2p3, 6.5.2.2p1, 6.3.2.1p3, p4). A call through a pointer to a
   function taking a pointer to an array is refused since #1404
   (reject/fnptr-array-param.c). Its output is fixed
   (fnptr-arrays2d.stdout, exit 0). */
int putchar(int c);

static int inc(int x) { return x + 1; }
static int dec(int x) { return x - 1; }
static int dbl(int x) { return 2 * x; }

static int (*t[2][2])(int) = { { inc, dec }, { dbl, inc } };

static void digit(int v) { putchar('0' + v % 10); }

int main(void) {
  int (*l[2][3])(int);
  l[0][0] = inc; l[0][1] = dec; l[0][2] = dbl;
  l[1][0] = dbl; l[1][1] = inc; l[1][2] = dec;
  int (*(*p)[3])(int) = l;
  int (*(*q)[2])(int) = t;
  digit(t[1][0](2));
  digit(p[1][1](3));
  digit(q[0][1](10));
  digit((*p)[2](4));
  digit(l[1][2](3));
  digit(p[0][0] == inc && q[1][1] == inc && p[1][0] != q[0][0]);
  putchar('\n');
  return 0;
}
