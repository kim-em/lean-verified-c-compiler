/* In the slice (original work, Apache-2.0): a structure with a member of
   type pointer to a variadic function, a function type outside the slice
   (Slice.fnPtrMemberOk), used whole and never through that member: its
   objects zero-initialised, assigned (`b = a`, `*pc = *pb`), passed and
   returned by value, and its bytes copied by `__builtin_memcpy`, the
   member's null pointer carried along. Accessing the member, or storing
   into it by an initialiser other than a null pointer constant, is
   refused (tests/intake/reject/fnptr-member*.c). As fn-ptr F3a admits
   such a structure (tests/intake/accept/fnptr-member-held.c), so does
   F3b-i, whose member admission is for the member's accesses only. */
typedef int (*V)(int, ...);
struct S { long k; V v; int t; int u; };

static struct S make(long k) {
  struct S s = {0};
  s.k = k;
  s.t = 3;
  return s;
}

static long sum(struct S s) { return s.k + s.t + s.u; }

int main(void) {
  struct S a = {0}, b, c, d, e;
  struct S *pb = &b, *pc = &c;
  int r = 0;
  a.k = 5;
  a.u = 2;
  b = a;
  *pc = *pb;
  d = make(7);
  __builtin_memcpy(&e, &d, sizeof d);
  if (b.k != 5 || b.u != 2 || c.k != 5 || c.u != 2) r |= 1;
  if (sum(c) != 7) r |= 2;
  if (sum(make(1)) != 4) r |= 4;
  if (e.k != 7 || e.t != 3 || e.u != 0) r |= 8;
  return r;
}
