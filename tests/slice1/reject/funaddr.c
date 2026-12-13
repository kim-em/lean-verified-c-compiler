/* Outside the first slice (original work, Apache-2.0).
   expect: slice1.type */
int g(int); int (*h(void))(int) { return g; }
