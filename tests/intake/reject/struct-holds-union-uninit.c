/* Outside the slice: an automatic structure without an initialiser that
   holds a union, whose other member would read the bytes beyond the one
   stored as indeterminate (original work, Apache-2.0).
   expect: slice.init */
struct t { int k; union { unsigned i; unsigned char c; } u; };
void g(struct t *);
int f(void) {
  struct t v;
  g(&v);
  v.u.c = 1;
  return (int)v.u.i;
}
