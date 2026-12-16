/* Outside the first slice (original work, Apache-2.0).
   expect: slice.type */
int g(int); int (*h(void))(int) { return g; }
