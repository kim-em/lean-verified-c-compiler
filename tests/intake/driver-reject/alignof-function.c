/* Original work, Apache-2.0; issue #980. expect: driver.alignof-function
   GNU __alignof__ of a function declared aligned(32): GCC 11 and 14 give
   32, the pinned lean-c-frontend (a467f1b8) folds it to 1. The driver
   refuses the query (Driver/GnuFold.lean) until the frontend's fix. With
   NEIGHBOUR defined (alignof-function-neighbour.c) the queries are the
   closest ones the frontend gets right, of the function's address (8),
   of a char at it (1) and of a function with no aligned attribute (1);
   the driver refuses them, as driver.alignof-expr for the cast, until
   the lcf#462 fix is pinned (accept/alignof-function-cast-free.c has
   the two without a cast). The program exits 0 when each query has
   GCC's value. */
void g(void) __attribute__((aligned(32)));
void f(void);
int main(void) {
#ifndef NEIGHBOUR
  return __alignof__(g) != 32; /* trigger */
#else
  return (__alignof__(&g) != 8) | (__alignof__(*(char *)g) != 1) << 1 | (__alignof__(f) != 1) << 2;
#endif
}
