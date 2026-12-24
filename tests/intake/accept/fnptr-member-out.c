/* In the slice (original work, Apache-2.0): a structure with a member of
   type pointer to a function type with a `long double` parameter (a
   variadic one until fn-ptr F3d), a function type outside the slice,
   used whole and never through that member: its objects
   zero-initialised, assigned (`b = a`, `*pc = *pb`), passed by pointer,
   and its bytes copied by `__builtin_memcpy`, the member's null pointer
   carried along, with its other members read. A use of the member is
   refused by type at the node using it (tests/intake/reject/
   fnptr-member*.c), and passing or returning a structure by value is
   outside the slice for every structure. As fn-ptr F3a admits such a
   structure (tests/intake/accept/fnptr-member-held.c), so does F3b-i
   (settled items 21 and 22). */
typedef int (*V)(int, long double);
struct S { long k; V v; int t; int u; };

static void fill(struct S *s, long k) {
  s->k = k;
  s->t = 3;
}

static long sum(const struct S *s) { return s->k + s->t + s->u; }

int main(void) {
  struct S a = {0}, b, c, d = {0}, e;
  struct S *pb = &b, *pc = &c;
  int r = 0;
  a.k = 5;
  a.u = 2;
  b = a;
  *pc = *pb;
  fill(&d, 7);
  __builtin_memcpy(&e, &d, sizeof d);
  if (b.k != 5 || b.u != 2 || c.k != 5 || c.u != 2) r |= 1;
  if (sum(&c) != 7) r |= 2;
  if (sum(&d) != 10) r |= 4;
  if (e.k != 7 || e.t != 3 || e.u != 0) r |= 8;
  return r;
}
