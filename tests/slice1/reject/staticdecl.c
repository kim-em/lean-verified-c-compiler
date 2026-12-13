/* Outside the first slice (original work, Apache-2.0).
   expect: slice1.static */
static int f(void);
int g(void) { return f(); }
