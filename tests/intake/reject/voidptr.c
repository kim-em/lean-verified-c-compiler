/* Outside the slice (original work, Apache-2.0): arithmetic on a void *,
   a GNU extension (C17 6.5.6p2 asks a pointer to a complete object type).
   expect: slice.expr */
void *f(void *p) { return p + 1; }
