// overlap: outside (the spike's untyped pointers could express the int round trip, but Spike/Lang.lean has no structure initialiser, member access or call, which this probe uses; milestone 4 C semantics, VerifiedCCSpec/C/Value.lean Conv.ptrToPtr)
// c11-expectation: none
// c11-cite: C17 6.3.2.3p1 (a pointer to an object type converted to void * and back compares equal to the original), 6.5.9p6; docs/design/SLICES.md, *void **
/* Pointers to live objects of int and of a structure converted to void *
   and back, implicitly and by casts: the results compare equal to the
   originals and designate the same objects (original work,
   Apache-2.0). Returns 7. */
struct s { int a; long b; };
static void *pass(void *p) { return p; }
int main(void) {
  int x = 3;
  struct s t = { 1, 2 };
  void *v = &x;
  int *ip = v;
  struct s *sp = (struct s *)pass(&t);
  if (ip != &x || sp != &t || (int *)(void *)&x != &x) return 0;
  *ip = 4;
  return x + sp->a + (int)sp->b;
}
