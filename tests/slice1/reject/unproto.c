/* Outside the first slice (original work, Apache-2.0).
   expect: slice1.function */
int f(); int g(void) { return f(); }
