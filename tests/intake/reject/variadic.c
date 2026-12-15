/* Outside the first slice (original work, Apache-2.0).
   expect: slice.function */
int printf(const char *, ...); int f(void) { return printf("x"); }
