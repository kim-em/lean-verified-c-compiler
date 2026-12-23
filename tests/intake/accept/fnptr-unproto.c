/* In the slice since fn-ptr F3e (original work, Apache-2.0): pointers to
   function types without a prototype, `T (*)()` (C17 6.7.6.3p14), as
   structure members and objects, initialised and assigned from functions
   with compatible types, prototyped (6.7.6.3p15: no ellipsis, and each
   parameter's type its own promotion) or not, and converted to and from
   prototyped ones (6.3.2.3p8, explicitly and by assignment, 6.5.16.1p1),
   and calls through them (6.5.2.2p6) with no argument. Since #1404 a
   call with arguments through such a pointer is refused (slice.call,
   Slice.checkIndirectRigid; reject/ext-bind-unproto-arg.c,
   fnptr-unproto-fnptr-arg.c): the indirect calls with arguments here are
   through prototyped pointers, converted back where needed, to definitions of the
   unit with and without a prototype, one of 22 pointers (past the sixth,
   on the stack), and to the foreign unit's (accept-env/fnptr-unproto.c,
   which returns pointers to them, since the unit taking the address of
   an external function is refused in a non-PIE compile,
   [driver.fn-addr-nopie]; the unit declares and calls each directly too,
   so that the linked model has their function blocks, which a call
   through a pointer needs in the model, docs/C-SEMANTICS.md c17-151): an
   old-style one with a `char *` parameter and a prototyped one. The poll
   list is the shape of Quake's net_main.c (`void (*procedure)()`), each
   procedure called with its argument only where it takes one, through
   `void (*)(void *)`. */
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
  return (a1 - a0 == 1) + (a2 - a0 == 2) + (a3 - a0 == 3) + (a4 - a0 == 4) + (a5 - a0 == 5) + (a6 - a0 == 6) + (a7 - a0 == 7) + (a8 - a0 == 8) + (a9 - a0 == 9) + (a10 - a0 == 10) + (a11 - a0 == 11) + (a12 - a0 == 12) + (a13 - a0 == 13) + (a14 - a0 == 14) + (a15 - a0 == 15) + (a16 - a0 == 16) + (a17 - a0 == 17) + (a18 - a0 == 18) + (a19 - a0 == 19) + (a20 - a0 == 20) + (a21 - a0 == 21) + 100 * *a21;
}

typedef int many_t(int *, int *, int *, int *, int *, int *, int *, int *, int *, int *, int *,
                   int *, int *, int *, int *, int *, int *, int *, int *, int *, int *, int *);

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
  int (*kp)(char *);
  void *vp;
  char s[4];
  int a[3];
  int b[22];
  int i;
  s[0] = 'a'; s[1] = 'b'; s[2] = 'c'; s[3] = 0;
  a[0] = 1; a[1] = 2; a[2] = 3;
  for (pp = &p1; pp; pp = pp->next) {
    if (pp->arg) ((void (*)(void *))pp->procedure)(pp->arg); else pp->procedure();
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
  put(((int (*)(char *))f)(s) + 1000 * ((int (*)(char *))f)(vp));
  for (i = 0; i < 22; i++) b[i] = i % 10;
  f = many;
  put(((many_t *)f)(&b[0], &b[1], &b[2], &b[3], &b[4], &b[5], &b[6], &b[7], &b[8], &b[9], &b[10], &b[11], &b[12], &b[13], &b[14], &b[15], &b[16], &b[17], &b[18], &b[19], &b[20], &b[21]));
  put(ext_klen(s) + 10 * (int)ext_diff(a + 2, a));
  kp = ext_klen_ptr();
  put(kp(vp) + 10 * kp(s + 1));
  g = (long (*)())ext_diff_ptr();
  put((int)((long (*)(int *, int *))g)(a + 2, a) + 10 * (int)((long (*)(int *, int *))g)(a + 1, a));
  g = 0;
  put(g == 0);
  return 0;
}
