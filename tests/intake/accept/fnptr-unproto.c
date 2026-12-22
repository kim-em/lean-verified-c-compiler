/* In the slice since fn-ptr F3e (original work, Apache-2.0): pointers to
   function types without a prototype, `T (*)()` (C17 6.7.6.3p14), as
   structure members and objects, initialised and assigned from functions
   with compatible types, prototyped (6.7.6.3p15: no ellipsis, and each
   parameter's type its own promotion) or not, and converted to and from
   prototyped ones (6.3.2.3p8, explicitly and by assignment, 6.5.16.1p1),
   and calls through them (6.5.2.2p6) with no argument or with pointers to
   object types or to void: to definitions of the unit with and without a
   prototype, one of 22 pointers (past the sixth, on the stack), and to
   the foreign unit's (accept-env/fnptr-unproto.c, which returns pointers
   to them, since the unit taking the address of an external function is
   refused in a non-PIE compile, [driver.fn-addr-nopie]; the unit declares
   and calls each directly too, so that the linked model has their blocks,
   C17 6.5.2.2p9): an old-style one with a `char *` parameter called with
   a `void *` argument (an exception of 6.5.2.2p6) and a prototyped one.
   The poll
   list is the shape of Quake's net_main.c (`void (*procedure)()`), each
   procedure called with its argument only where it takes one. */
int putchar(int c);
int ext_klen(char *s);
long ext_diff(int *a, int *b);
int (*ext_klen_ptr(void))(char *s);
long (*ext_diff_ptr(void))(int *a, int *b);

struct poll { struct poll *next; void (*procedure)(); void *arg; };

static int hits;
static void bump(void *p) { hits = hits + *(int *)p; }
static void tick(void) { hits = hits + 100; }
static int seven(void) { return 7; }
static int kfirst(p) char *p; { return p[0]; }
static int many(int *a0, int *a1, int *a2, int *a3, int *a4, int *a5, int *a6, int *a7, int *a8, int *a9, int *a10, int *a11, int *a12, int *a13, int *a14, int *a15, int *a16, int *a17, int *a18, int *a19, int *a20, int *a21) {
  return *a0 + 10 * *a6 + 100 * *a7 + 1000 * *a21 + 10000 * (a20 - a19);
}

static int k = 3;
static struct poll p2 = { 0, tick, 0 };
static struct poll p1 = { &p2, bump, &k };
static int (*sev)() = seven;

static void put(int v) {
  char b[12];
  int i = 0;
  if (v < 0) { putchar('-'); v = -v; }
  do { b[i++] = (char)('0' + v % 10); v /= 10; } while (v);
  while (i) putchar(b[--i]);
  putchar('\n');
}

int main(void) {
  struct poll *pp;
  void (*q)(void *);
  void (*t)(void);
  int (*f)();
  long (*g)();
  void *vp;
  char s[4];
  int a[3];
  int b[22];
  int i;
  s[0] = 'a'; s[1] = 'b'; s[2] = 'c'; s[3] = 0;
  a[0] = 1; a[1] = 2; a[2] = 3;
  for (pp = &p1; pp; pp = pp->next) {
    if (pp->arg) pp->procedure(pp->arg); else pp->procedure();
  }
  put(hits);
  q = p1.procedure;
  q(&k);
  t = (void (*)(void))p2.procedure;
  t();
  put(hits);
  p1.procedure = (void (*)())t;
  p1.procedure();
  put(hits + 1000 * (p1.procedure == tick) + 10000 * ((void (*)(void *))p1.procedure != q));
  put(sev() + 10 * (sev != 0));
  f = kfirst;
  vp = s;
  put(f(s) + 1000 * f(vp));
  for (i = 0; i < 22; i++) b[i] = i % 10;
  f = many;
  put(f(&b[0], &b[1], &b[2], &b[3], &b[4], &b[5], &b[6], &b[7], &b[8], &b[9], &b[10], &b[11], &b[12], &b[13], &b[14], &b[15], &b[16], &b[17], &b[18], &b[19], &b[20], &b[21]));
  put(ext_klen(s) + 10 * (int)ext_diff(a + 2, a));
  f = ext_klen_ptr();
  put(f(vp) + 10 * f(s + 1));
  g = ext_diff_ptr();
  put((int)g(a + 2, a) + 10 * (int)g(a + 1, a));
  g = 0;
  put(g == 0);
  return 0;
}
