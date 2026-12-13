/* Outside the first slice (original work, Apache-2.0).
   expect: slice1.stmt */
int f(int n) { int s = 0; for (; n > 0; n--) s += n; return s; }
