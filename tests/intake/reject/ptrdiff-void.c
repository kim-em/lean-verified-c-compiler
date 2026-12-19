/* Outside the slice: a subtraction of two 'void *' operands, a
   constraint violation in C17 (6.5.6p3 asks pointers to complete object
   types) that GNU C defines as if the element size were 1 (original
   work, Apache-2.0).
   expect: slice.expr */
static char buf[8];
long f(void) {
  void *p = &buf[6], *q = &buf[1];
  return p - q;
}
