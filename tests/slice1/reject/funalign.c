/* Outside the first slice (original work, Apache-2.0): GNU aligned(N) on
   a declaration of a function that the unit defines asks for code
   alignment, which the slice does not model.
   expect: slice1.align */
int f(void) __attribute__((aligned(64)));
int f(void) { return 0; }
