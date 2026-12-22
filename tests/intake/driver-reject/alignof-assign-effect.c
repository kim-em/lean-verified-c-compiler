/* Original work, Apache-2.0; issues #980 and #1135. expect: driver.alignof-assign
   GNU __alignof__ of a char lvalue reached through a cast of a pointer
   compound assignment whose offset has a side effect (p += (i = 0)): GCC
   14 gives 1, the alignment of char, and the pinned lean-c-frontend
   (d4fe3bf7) folds it to 8, the assigned pointer's target's alignment,
   without looking at the offset (#1417 round 1). The driver refuses the
   query (Driver/GnuFold.lean) until the frontend's fix. With NEIGHBOUR
   defined (accept/alignof-assign-effect-neighbour.c) the queries are the
   closest ones the frontend gets right: through the cast of the pointer
   itself (8) and through the compound assignment with no cast (8).
   The program exits 0 when each query has GCC's value. */
long x[2];
long *p = x;
int i;
int main(void) {
#ifndef NEIGHBOUR
  return __alignof__(*(char *)(p += (i = 0))) != 1; /* trigger */
#else
  return (__alignof__(*(char *)p) != 8) | (__alignof__(*(p += (i = 0))) != 8) << 1;
#endif
}
