/* In the slice since fn-ptr F3b-ii (original work, Apache-2.0): pointers
   to functions whose signatures hold pointers to structures and unions,
   at any depth (C17 6.7.6.3): a callback on a structure (`each`), one
   returned by another (`int (*)(struct s *)`; a call through a pointer
   to a function returning one is refused since #1404,
   reject/fnptr-fnptr-result.c),
   a union pointer, a self-referential table of operations (`struct ops`,
   a member taking a pointer to its own structure) and an untagged
   structure named by a typedef, as nauty's statsblk is. No entry has a
   twin (slice.fnptr-twin), so none is refused. */
int putchar(int c);

struct s { int a; };
static int get(struct s *p) { return p->a; }
static int put(struct s *p) { p->a += 1; return p->a; }
static void each(struct s *v, int n, int (*f)(struct s *)) {
  for (int i = 0; i < n; i++) f(&v[i]);
}
static int (*pick(void))(struct s *) { return get; }

union u { int i; long l; };
static int geti(union u *p) { return p->i; }

struct ops { int n; int (*step)(struct ops *); };
static int bump(struct ops *o) { o->n += 2; return o->n; }

typedef struct { int runs; long nodes; } stats;
static void count(stats *st) { st->runs += 1; st->nodes += 10; }
static void run(void (*cb)(stats *), stats *st) { cb(st); cb(st); }

static void digit(int d) { putchar('0' + d % 10); }

int main(void) {
  struct s v[3] = {{1}, {2}, {3}};
  each(v, 3, put);
  int (*g)(struct s *) = pick();
  digit(g(&v[0])); digit(g(&v[2]));
  union u w = { 7 };
  int (*h)(union u *) = geti;
  digit(h(&w));
  struct ops o = { 1, bump };
  digit(o.step(&o));
  stats st = { 0, 0 };
  run(count, &st);
  digit(st.runs); digit((int)(st.nodes / 10));
  putchar('\n');
  return 0;
}
