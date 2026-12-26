/* Outside the slice (original work, Apache-2.0): an automatic volatile
   object with no initialiser (Slice.compFunction; a completeness limit,
   the third volatile flip's R4).
   expect: slice.volatile */
int f(void) { volatile int x; x = 1; return x; }
