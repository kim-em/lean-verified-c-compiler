/* Original work, Apache-2.0; issue #980. expect: driver.alignof-assign
   GNU __alignof__ of a char lvalue reached through the result of a
   pointer assignment converted by a cast (an operand that is not
   evaluated): GCC 11 and 14 give 8, the alignment of
   the assigned pointer's target; lean-c-frontend at a467f1b8 folded it
   to 1. The current pin (d4fe3bf7) gives 8, but still folds a compound
   assignment whose offset has a side effect to a wrong value
   (alignof-assign-effect.c, #1417), so the driver refuses the shape
   (Driver/GnuFold.lean) until the frontend's fix. With NEIGHBOUR defined
   (accept/alignof-assign-neighbour.c) the queries are the closest ones
   the scan admits, through the cast of the pointer itself (8)
   and through the assignment with no cast (8).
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
