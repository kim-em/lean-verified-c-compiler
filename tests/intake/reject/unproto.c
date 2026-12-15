/* Outside the first slice (original work, Apache-2.0).
   expect: slice.function */
int f(); int g(void) { return f(); }
