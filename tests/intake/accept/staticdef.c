/* In the first slice (original work, Apache-2.0): a static prototype
   whose definition follows. */
static int f(void);
static int f(void) { return 0; }
int g(void) { return f(); }
