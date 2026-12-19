/* Outside the slice (original work, Apache-2.0): a pointer subtraction
   whose operands store into two members of one union, unsequenced
   (C17 6.5p3). C17 6.5p2 sees two objects, but the semantics counts two
   accesses to the same bytes at the same size as one scalar's
   (`Touch.Same`), so the intake keeps the pair out (docs/C-SEMANTICS.md,
   *Union members of the same size at the same offset*). The
   subtraction's operands take the full-expression walk as other binary
   operators' do.
   expect: slice.union-unseq */
static int a[2];
static union { int x; unsigned y; } u = {0};
long f(void) {
  return ((u.x = 1), a + 1) - ((u.y = 2U), a);
}
