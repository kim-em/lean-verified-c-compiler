/* Outside the slice: an automatic structure without an initialiser that
   holds a union. On the Step.initIndet path, if g neither stores to nor
   reads (through a character view, which would pick) the union's bytes,
   its other member would read the bytes beyond the one stored as
   indeterminate; the declaration is refused whatever g does (original
   work, Apache-2.0).
   expect: slice.init */
struct t { int k; union { unsigned i; unsigned char c; } u; };
void g(struct t *);
int f(void) {
  struct t v;
  g(&v);
  v.u.c = 1;
  return (int)v.u.i;
}
