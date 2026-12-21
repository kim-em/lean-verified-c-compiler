/* In the slice (original work, Apache-2.0); #599 C2, Codex round 2.
   EXPECTED IMPRECISION, tracked in #455 (docs/C-SEMANTICS.md, *`slice.pun`
   and member chains*, the escaping-address sentence): the address of a
   byte member formed through a type-changing conversion,
   &((struct S *)&g)->c, escapes into a pointer object, and the later
   *p, unsequenced with the store through q (to g.i, a distinct member,
   C17 6.7.2.1p16, 6.5p2), keeps its representation flag in the
   semantics, a spurious conflict. C17 defines the program; the order of
   the two operands is unspecified, so it prints only what holds in
   either order. */
int putchar(int c);

struct S { unsigned char c; };
static union U { unsigned i; struct S s; } g = { .i = 0 };

static int f(void) {
  unsigned *q = (unsigned *)&g;
  unsigned char *p = &((struct S *)&g)->c;
  return (*q = 1u) + *p;
}

int main(void) {
  int r = f();
  putchar(r >= 1 && r <= 2 ? 'y' : 'n');
  putchar('\n');
  return 0;
}
