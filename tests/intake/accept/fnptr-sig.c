/* In the slice since fn-ptr F3b-i (original work, Apache-2.0): pointers
   to functions as parameters and results (C17 6.7.6.3), also nested in a
   function type (`sel`, called through a pointer too, and `hof`), as
   structure and union members, static and local, and arrays of them
   (6.7.2.1), `&f` (6.5.3.2p3: a pointer to `f`, equal to its decay,
   6.5.9p6) and `&*fp` (6.5.3.2p3: the operators cancel, so it is `fp`;
   `&*z` of a null `z` is `z`), and conversions between two pointer
   to function types and back (6.3.2.3p8: the result compares equal to
   the original pointer, and a call through it at the function's own type
   is defined). */
int putchar(int c);

typedef int (*unop)(int);
static int inc(int x) { return x + 1; }
static int dbl(int x) { return 2 * x; }
static long linc(long x) { return x + 1; }
int neg(int x) { return -x; }

static int apply(unop f, int x) { return f(x); }
static unop pick(int i) { return i ? dbl : inc; }
static unop pick2(int i) { if (i) return &neg; return &inc; }
static int twice(int (*f)(int), int x) { return f(f(x)); }
static int (*sel(int i, int (*a)(int), int (*b)(int)))(int) { return i ? a : b; }
static int hof(int (*g)(int (*)(int), int), int x) { return g(dbl, x); }

struct ops { int (*f)(int); unop g; int (*tab[2])(int); int n; };
static struct ops o = { inc, &dbl, { neg, inc }, 3 };
struct ops2 { struct ops in; unop h; };
union cb { unop f; long n; };
static union cb su = { inc };
static int (*(*selp)(int, int (*)(int), int (*)(int)))(int) = sel;

static void put(int v) {
  char b[12];
  int i = 0;
  if (v < 0) { putchar('-'); v = -v; }
  do { b[i++] = (char)('0' + v % 10); v /= 10; } while (v);
  while (i) putchar(b[--i]);
  putchar('\n');
}

/* `&*(npick = npick + 1, r)` is that comma expression (6.5.3.2p3: the
   operand is evaluated, its side effect once); `npick`, counting cpick's
   one call and that increment, is read in the next full expression
   (6.8p4, 5.1.2.3p4). `&*` of a call itself
   is refused (#908, reject/fnptr-addr-deref-call.c). `none` returns a
   null pointer to a function, and a null one converts to a null one of
   another function pointer type (6.3.2.3p4, p8). */
static int npick;
static unop cpick(void) { npick = npick + 1; return dbl; }
static unop none(void) { return 0; }

/* Arrays of arrays of function pointers and a pointer to a row of them
   (in the slice with the arrays of arrays, Slice.Ty.arr), one as a
   parameter. */
static int (*grid[2][2])(int) = {{inc, dbl}, {dbl, inc}};
static int rowcall(int (*(*row)[2])(int), int i, int x) { return (*row)[i](x); }

/* A structure whose only member is a function pointer (no padding in
   the x86-64 System V layout, though C17 6.7.2.1p17 allows trailing
   padding; padding would matter to the copy, 6.2.6.1p6), assigned whole (6.5.16.1p2: the copy carries the pointer),
   also through pointers to it (`*d = *s`),
   and a static object initialised from a conversion to another function
   pointer type, converted back before the call (6.3.2.3p8), on the
   static-data path. */
struct one { unop f; };
static void copy1(struct one *d, const struct one *s) { *d = *s; }
typedef long (*lop)(long);
static lop saved = (lop)&inc;

int main(void) {
  struct ops l = { dbl, inc, { inc, dbl }, 1 };
  struct ops2 w = { { inc, inc, { inc, inc }, 0 }, inc };
  unop p;
  int (*q)(int);
  long (*lq)(long);
  unop z = 0;
  union cb u = { dbl };
  unop r;
  put(apply(inc, 1) + apply(&dbl, 3));
  put(pick(1)(5) + pick(0)(50) + pick2(1)(2) + pick2(0)(20));
  put(twice(inc, 0) + twice(&*dbl, 1));
  put(sel(1, inc, dbl)(7) + sel(0, inc, dbl)(70));
  put(hof(twice, 3) + hof(apply, 4));
  put(o.f(1) + o.g(1) + o.tab[0](1) + 10 * o.tab[1](1) + l.f(2) + l.tab[1](3));
  w.in.f = o.f; w.in.g = o.g; w.h = l.g;
  put(w.in.g(10) + w.h(10) + w.in.f(10));
  o.f = neg;
  put(o.f(5));
  p = (unop)linc;
  lq = (long (*)(long))p;
  put((int)lq(41));
  put(lq == linc);
  q = (int (*)(int))(void (*)(void))inc;
  put(q(1));
  put((&inc == inc) + (o.g == dbl) + (p != (unop)linc) + (&*q == inc));
  put(apply(pick(0), 100));
  put(selp(1, inc, dbl)(7) + selp(0, inc, dbl)(70) + (&*z == 0) + (&*z == z));
  put(u.f(4) + su.f(6));
  u.f = &neg;
  put(u.f(4) + apply(u.f, 1));
  r = cpick();
  r = &*(npick = npick + 1, r);
  put((r == dbl) + 10 * npick);
  put((none() == 0) + ((long (*)(long))none() == 0) + 10 * ((long (*)(long))z == 0) + 100 * ((unop)(long (*)(long))z == z) + 1000 * ((unop)(long (*)(long))r == r));
  put(grid[0][1](3) + grid[1][1](3) + rowcall(grid + 1, 0, 4) + rowcall(&grid[0], 0, 9));
  {
    struct one src = { inc }, dst = { dbl };
    dst = src;
    put(dst.f(41) + 100 * ((unop)saved)(41) + 10000 * ((unop)saved == inc));
    src.f = dbl;
    copy1(&dst, &src);
    put(dst.f(21));
  }
  return 0;
}
