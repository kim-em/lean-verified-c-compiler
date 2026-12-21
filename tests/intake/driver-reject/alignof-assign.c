/* Original work, Apache-2.0; issue #980. expect: driver.alignof-assign
   GNU __alignof__ of a char lvalue reached through the result of a
   pointer assignment converted by a cast (an operand that is not
   evaluated): GCC 11 and 14 give 8, the alignment of
   the assigned pointer's target, the pinned lean-c-frontend (a467f1b8)
   folds it to 1. The driver refuses the query (Driver/GnuFold.lean)
   until the frontend's fix. With NEIGHBOUR defined
   (alignof-assign-neighbour.c) the queries are the closest ones the
   frontend gets right, through the cast of the pointer itself (8) and
   through the assignment with no cast (8); the driver refuses them too,
   as driver.alignof-expr, until the lcf#462 fix is pinned.
   The program exits 0 when each query has GCC's value. */
long x[2], y[2];
long *p = x, *q = y;
int main(void) {
#ifndef NEIGHBOUR
  return __alignof__(*(char *)(p = q)) != 8; /* trigger */
#else
  return (__alignof__(*(char *)p) != 8) | (__alignof__(*(p = q)) != 8) << 1;
#endif
}
